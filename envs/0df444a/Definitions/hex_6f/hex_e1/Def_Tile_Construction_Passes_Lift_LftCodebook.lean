-- Prove2me | Definitions.hex_6f.hex_e1.Def_Tile_Construction_Passes_Lift_LftCodebook
-- name    : Tile_Construction_Passes_Lift_LftCodebook
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:52:46.930338+00:00
-- url     : https://prove2.me/theorems/6fe177ff-33a4-4941-9680-55cd36ee54ac
-- title:
--   Tile.Construction.Passes.Lift.LftCodebook
-- statement:
--   C13(b)'s closed LIFT_1 source controller and its printed boundary map.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.LftCodebook` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/LftCodebook.lean

import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Mathlib
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCodebook

open Tile.Construction.Passes.Lift.SourceBits

open _root_.Tile.Construction.Passes.Lift.Lft1Control (State written step)

/-- The three native turns, excluding the malformed numeric digit 2. -/
inductive Turn where
  | zero | one | three

def Turn.target : Turn → Nat
  | .zero => 1
  | .one => 6
  | .three => 11

theorem Turn.target_pos (turn : Turn) : 0 < turn.target := by
  cases turn <;> decide

theorem Turn.target_le (turn : Turn) : turn.target ≤ 11 := by
  cases turn <;> decide

/-- Exactly 27 nonfinal source states and three absorbing receipts.
`post true` and `final true` mean D; false means T. -/
inductive Boundary where
  | d00 | d10 | d12
  | pre (turn : Turn) (count : Fin turn.target)
  | scan (position nonzero : Bool)
  | post (nonzero : Bool)
  | final (nonzero : Bool)
  | bad

def Nonfinal : Boundary → Prop
  | .final _ | .bad => False
  | _ => True

def Absorbing : Boundary → Prop
  | .final _ | .bad => True
  | _ => False

/-- Literal unmutated symbol step, closed by the compiler's copying
END/bad receipts. All 64 input patterns use the exact TRAVEL classifier. -/
def sourceStep : Boundary → Bit6 → Bit6 × Boundary
  | .d00, x =>
      if travelKind x = .digit then
        (x,if x 4 then .d12 else .d10)
      else (x,.bad)
  | .d10, x =>
      if travelKind x = .digit then
        (x,if x 4 then .pre .one ⟨0,Turn.one.target_pos⟩
          else .pre .zero ⟨0,Turn.zero.target_pos⟩)
      else (x,.bad)
  | .d12, x =>
      if travelKind x = .digit ∧ x 4 = true then
        (x,.pre .three ⟨0,Turn.three.target_pos⟩)
      else (x,.bad)
  | .pre turn count, x =>
      match travelKind x with
      | .bit => (x,.pre turn count)
      | .sep =>
          if x 4 then (x,.bad)
          else if hit : count.val + 1 = turn.target then
            (separator true,.scan false false)
          else (x,.pre turn ⟨count.val + 1,by
            have bound := count.isLt
            omega⟩)
      | _ => (x,.bad)
  | .scan position nonzero, x =>
      match travelKind x with
      | .bit => (x,.scan (!position) (nonzero || (position && x 4)))
      | .sep => if position || x 4 then (x,.bad) else (x,.post nonzero)
      | _ => (x,.bad)
  | .post nonzero, x =>
      match travelKind x with
      | .terminal => (x,.final nonzero)
      | .bad => (x,.bad)
      | .sep => if x 4 then (x,.bad) else (x,.post nonzero)
      | _ => (x,.post nonzero)
  | .final nonzero, x => (x,.final nonzero)
  | .bad, x => (x,.bad)

/-- The only literal row list added here is the paper's eleven-entry map
by remaining separator distance 1,...,11. It is not a controller table. -/
def preRow (distance : Fin 11) : _root_.Tile.Construction.Passes.Lift.Lft1Control.State :=
  ![86,98,8,79,89,78,133,147,138,111,110] distance

def phi : Boundary → _root_.Tile.Construction.Passes.Lift.Lft1Control.State
  | .d00 => 36
  | .d10 => 146
  | .d12 => 64
  | .pre turn count => preRow ⟨turn.target - count.val - 1,by
      have positive := turn.target_pos
      have upper := turn.target_le
      have bound := count.isLt
      omega⟩
  | .scan false false => 14
  | .scan false true => 21
  | .scan true false => 68
  | .scan true true => 19
  | .post true => 145
  | .post false => 129
  | .final true => 0
  | .final false => 1
  | .bad => 2

/-- Read the installed bit table left to right, retaining every output. -/
def tableRun : _root_.Tile.Construction.Passes.Lift.Lft1Control.State → List Bool → List Bool ×
    _root_.Tile.Construction.Passes.Lift.Lft1Control.State
  | state, [] => ([],state)
  | state, read :: input =>
      let rest := tableRun (_root_.Tile.Construction.Passes.Lift.Lft1Control.step state read) input
      (_root_.Tile.Construction.Passes.Lift.Lft1Control.written state read :: rest.1,rest.2)

/-- C13(b): nonbad source steps commute with the printed map; failing
nonfinal steps constrain only the final row, never the emitted bits.
The separate absorber clause supplies all 192 copying equations. -/
def Codebook : Prop :=
  (_root_.Tile.Construction.Passes.Lift.Lft1Control.written
      _root_.Tile.Construction.Passes.Lift.Lft1Control.initial true = true ∧
    _root_.Tile.Construction.Passes.Lift.Lft1Control.step
        _root_.Tile.Construction.Passes.Lift.Lft1Control.initial true = phi .d00 ∧
    _root_.Tile.Construction.Passes.Lift.Lft1Control.step
        _root_.Tile.Construction.Passes.Lift.Lft1Control.initial false = phi .bad) ∧
  (∀ (state : Boundary), Nonfinal state → ∀ input : Bit6,
    ((sourceStep state input).2 ≠ .bad →
      tableRun (phi state) (bits input) =
        (bits (sourceStep state input).1,phi (sourceStep state input).2)) ∧
    ((sourceStep state input).2 = .bad →
      (tableRun (phi state) (bits input)).2 = phi .bad)) ∧
  (∀ (state : Boundary), Absorbing state → ∀ input : Bit6,
    tableRun (phi state) (bits input) = (bits input,phi state)) ∧
  _root_.Tile.Construction.Passes.Lift.Lft1Control.finalKey (phi (.final true)) = some .D ∧
  _root_.Tile.Construction.Passes.Lift.Lft1Control.finalKey (phi (.final false)) = some .T ∧
  _root_.Tile.Construction.Passes.Lift.Lft1Control.finalKey (phi .bad) = some .dormantBad

/-- The literal header row copies the marker and enters the printed map;
its zero branch enters the actual bad receipt. -/
theorem header_facts :
    _root_.Tile.Construction.Passes.Lift.Lft1Control.written
      _root_.Tile.Construction.Passes.Lift.Lft1Control.initial true = true ∧
    _root_.Tile.Construction.Passes.Lift.Lft1Control.step
      _root_.Tile.Construction.Passes.Lift.Lft1Control.initial true = phi .d00 ∧
    _root_.Tile.Construction.Passes.Lift.Lft1Control.step
      _root_.Tile.Construction.Passes.Lift.Lft1Control.initial false = phi .bad :=
  ⟨rfl,rfl,rfl⟩

/-- Each actual absorbing row is an identity on an arbitrary input bit. -/
theorem absorbing_bit (state : Boundary) (held : Absorbing state) (read : Bool) :
    _root_.Tile.Construction.Passes.Lift.Lft1Control.written (phi state) read = read ∧
    _root_.Tile.Construction.Passes.Lift.Lft1Control.step (phi state) read = phi state := by
  cases state
  case final mode => cases mode <;> cases read <;> exact ⟨rfl,rfl⟩
  case bad => cases read <;> exact ⟨rfl,rfl⟩
  all_goals cases held

/-- Absorber correctness for arbitrary bit words follows by induction;
there is no enumeration of six-bit inputs. -/
theorem absorbing_run (state : Boundary) (held : Absorbing state) (input : List Bool) :
    tableRun (phi state) input = (input,phi state) := by
  induction input with
  | nil => rfl
  | cons read input ih =>
      have one := absorbing_bit state held read
      simp only [tableRun,one.1,one.2,ih]

theorem receipt_keys :
    _root_.Tile.Construction.Passes.Lift.Lft1Control.finalKey (phi (.final true)) = some .D ∧
    _root_.Tile.Construction.Passes.Lift.Lft1Control.finalKey (phi (.final false)) = some .T ∧
    _root_.Tile.Construction.Passes.Lift.Lft1Control.finalKey (phi .bad) = some .dormantBad :=
  ⟨rfl,rfl,rfl⟩

/-- The printed pre map depends only on this remaining-distance index. -/
def remaining (turn : Turn) (count : Fin turn.target) : Fin 11 :=
  ⟨turn.target - count.val - 1,by
    have positive := turn.target_pos
    have upper := turn.target_le
    have bound := count.isLt
    omega⟩

theorem phi_pre (turn : Turn) (count : Fin turn.target) :
    phi (.pre turn count) = preRow (remaining turn count) := rfl

theorem hit_iff_remaining_zero (turn : Turn) (count : Fin turn.target) :
    count.val + 1 = turn.target ↔ (remaining turn count).val = 0 := by
  have bound := count.isLt
  dsimp only [remaining]
  omega

/-- Only the digit payload is split; the other five bits are fixed by
the source symbol constructor. -/
theorem d00_digit (value : Bool) :
    tableRun (phi .d00) (bits (digit value)) =
      (bits (digit value),phi (if value then .d12 else .d10)) := by
  cases value <;> rfl

theorem d10_digit (value : Bool) :
    tableRun (phi .d10) (bits (digit value)) =
      (bits (digit value),if value then phi (.pre .one ⟨0,Turn.one.target_pos⟩)
        else phi (.pre .zero ⟨0,Turn.zero.target_pos⟩)) := by
  cases value <;> rfl

theorem d12_digit :
    tableRun (phi .d12) (bits (digit true)) =
      (bits (digit true),phi (.pre .three ⟨0,Turn.three.target_pos⟩)) := rfl

/-- Eleven actual source-distance roots, with one BIT payload; this
does not enumerate the 27-by-64 controller correspondence. -/
theorem pre_bit (distance : Fin 11) (value : Bool) :
    tableRun (preRow distance) (bits (bit value)) =
      (bits (bit value),preRow distance) := by
  fin_cases distance <;> cases value <;> rfl

theorem pre_sep_hit :
    tableRun (preRow 0) (bits (separator false)) =
      (bits (separator true),phi (.scan false false)) := rfl

theorem pre_sep_nonhit (distance : Fin 11) (nonhit : 0 < distance.val) :
    tableRun (preRow distance) (bits (separator false)) =
      (bits (separator false),preRow ⟨distance.val - 1,by
        have bound := distance.isLt
        omega⟩) := by
  fin_cases distance <;> norm_num at nonhit <;> rfl

theorem scan_bit (position nonzero value : Bool) :
    tableRun (phi (.scan position nonzero)) (bits (bit value)) =
      (bits (bit value),phi (.scan (!position) (nonzero || (position && value)))) := by
  cases position <;> cases nonzero <;> cases value <;> rfl

theorem scan_separator (nonzero : Bool) :
    tableRun (phi (.scan false nonzero)) (bits (separator false)) =
      (bits (separator false),phi (.post nonzero)) := by
  cases nonzero <;> rfl

theorem post_bit (mode value : Bool) :
    tableRun (phi (.post mode)) (bits (bit value)) =
      (bits (bit value),phi (.post mode)) := by
  cases mode <;> cases value <;> rfl

theorem post_digit (mode value : Bool) :
    tableRun (phi (.post mode)) (bits (digit value)) =
      (bits (digit value),phi (.post mode)) := by
  cases mode <;> cases value <;> rfl

theorem post_segment (mode value : Bool) :
    tableRun (phi (.post mode)) (bits (segment value)) =
      (bits (segment value),phi (.post mode)) := by
  cases mode <;> cases value <;> rfl

theorem post_record (mode walker dagger : Bool) :
    tableRun (phi (.post mode)) (bits (record walker dagger)) =
      (bits (record walker dagger),phi (.post mode)) := by
  cases mode <;> cases walker <;> cases dagger <;> rfl

theorem post_separator (mode : Bool) :
    tableRun (phi (.post mode)) (bits (separator false)) =
      (bits (separator false),phi (.post mode)) := by
  cases mode <;> rfl

theorem post_end (mode : Bool) :
    tableRun (phi (.post mode)) (bits endSymbol) =
      (bits endSymbol,phi (.final mode)) := by
  cases mode <;> rfl

/-- Both actual post roots copy all five flag payload bits, including
bit5. Each local fact is one visited installed row, for an arbitrary bit;
the payload is never enumerated as 32 complete symbols. -/
theorem post_flag (mode b1 b2 b3 b4 b5 : Bool) :
    tableRun (phi (.post mode)) (bits (make true b1 b2 b3 b4 b5)) =
      (bits (make true b1 b2 b3 b4 b5),phi (.post mode)) := by
  cases mode
  case false =>
    have root : written (129 : State) true = true ∧ step (129 : State) true = 5 := ⟨rfl,rfl⟩
    have c5 (b : Bool) : written (5 : State) b = b ∧ step (5 : State) b = 114 := by
      cases b <;> exact ⟨rfl,rfl⟩
    have c114 (b : Bool) : written (114 : State) b = b ∧ step (114 : State) b = 12 := by
      cases b <;> exact ⟨rfl,rfl⟩
    have c12 (b : Bool) : written (12 : State) b = b ∧ step (12 : State) b = 99 := by
      cases b <;> exact ⟨rfl,rfl⟩
    have c99 (b : Bool) : written (99 : State) b = b ∧ step (99 : State) b = 18 := by
      cases b <;> exact ⟨rfl,rfl⟩
    have c18 (b : Bool) : written (18 : State) b = b ∧ step (18 : State) b = 129 := by
      cases b <;> exact ⟨rfl,rfl⟩
    change tableRun (129 : State) [true,b1,b2,b3,b4,b5] = ([true,b1,b2,b3,b4,b5],129)
    simp only [tableRun,root.1,root.2,(c5 b1).1,(c5 b1).2,(c114 b2).1,(c114 b2).2,
      (c12 b3).1,(c12 b3).2,(c99 b4).1,(c99 b4).2,(c18 b5).1,(c18 b5).2]
  case true =>
    have root : written (145 : State) true = true ∧ step (145 : State) true = 4 := ⟨rfl,rfl⟩
    have c4 (b : Bool) : written (4 : State) b = b ∧ step (4 : State) b = 76 := by
      cases b <;> exact ⟨rfl,rfl⟩
    have c76 (b : Bool) : written (76 : State) b = b ∧ step (76 : State) b = 28 := by
      cases b <;> exact ⟨rfl,rfl⟩
    have c28 (b : Bool) : written (28 : State) b = b ∧ step (28 : State) b = 63 := by
      cases b <;> exact ⟨rfl,rfl⟩
    have c63 (b : Bool) : written (63 : State) b = b ∧ step (63 : State) b = 77 := by
      cases b <;> exact ⟨rfl,rfl⟩
    have c77 (b : Bool) : written (77 : State) b = b ∧ step (77 : State) b = 145 := by
      cases b <;> exact ⟨rfl,rfl⟩
    change tableRun (145 : State) [true,b1,b2,b3,b4,b5] = ([true,b1,b2,b3,b4,b5],145)
    simp only [tableRun,root.1,root.2,(c4 b1).1,(c4 b1).2,(c76 b2).1,(c76 b2).2,
      (c28 b3).1,(c28 b3).2,(c63 b4).1,(c63 b4).2,(c77 b5).1,(c77 b5).2]

/-- Reconstructing a symbol uses its six positions, not a symbol census. -/
theorem make_eta (x : Bit6) : make (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x := by
  funext index
  fin_cases index <;> rfl

theorem bit_of_kind (x : Bit6) (kind : travelKind x = .bit) : x = bit (x 4) := by
  have shape : x 0 = false ∧ x 1 = false ∧ x 2 = false ∧ x 3 = false ∧ x 5 = false := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      cases h5 : x 5 <;> simp_all [travelKind,bKind,ite_eq_iff]
  rcases shape with ⟨h0,h1,h2,h3,h5⟩
  calc
    x = make (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := (make_eta x).symm
    _ = bit (x 4) := by simp only [h0,h1,h2,h3,h5,bit]

theorem sep_of_kind (x : Bit6) (kind : travelKind x = .sep) : x = separator (x 4) := by
  have shape : x 0 = false ∧ x 1 = false ∧ x 2 = false ∧ x 3 = true ∧ x 5 = false := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      cases h5 : x 5 <;> simp_all [travelKind,bKind,ite_eq_iff]
  rcases shape with ⟨h0,h1,h2,h3,h5⟩
  calc
    x = make (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := (make_eta x).symm
    _ = separator (x 4) := by simp only [h0,h1,h2,h3,h5,separator]

theorem digit_of_kind (x : Bit6) (kind : travelKind x = .digit) : x = digit (x 4) := by
  have shape : x 0 = false ∧ x 1 = true ∧ x 2 = false ∧ x 3 = true ∧ x 5 = false := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      cases h5 : x 5 <;> simp_all [travelKind,bKind,ite_eq_iff]
  rcases shape with ⟨h0,h1,h2,h3,h5⟩
  calc
    x = make (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := (make_eta x).symm
    _ = digit (x 4) := by simp only [h0,h1,h2,h3,h5,digit]

theorem record_of_kind (x : Bit6) (kind : travelKind x = .record) :
    x = record (x 4) (x 5) := by
  have shape : x 0 = false ∧ x 1 = false ∧ x 2 = true ∧ x 3 = true := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      simp_all [travelKind,bKind,ite_eq_iff]
  rcases shape with ⟨h0,h1,h2,h3⟩
  calc
    x = make (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := (make_eta x).symm
    _ = record (x 4) (x 5) := by simp only [h0,h1,h2,h3,record]

theorem segment_of_kind (x : Bit6) (kind : travelKind x = .segment) :
    x = Tile.Construction.Passes.Lift.SourceBits.segment (x 4) := by
  have shape : x 0 = false ∧ x 1 = true ∧ x 2 = false ∧ x 3 = false ∧ x 5 = false := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      cases h5 : x 5 <;> simp_all [travelKind,bKind,ite_eq_iff]
  rcases shape with ⟨h0,h1,h2,h3,h5⟩
  calc
    x = make (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := (make_eta x).symm
    _ = Tile.Construction.Passes.Lift.SourceBits.segment (x 4) := by
      simp only [h0,h1,h2,h3,h5,Tile.Construction.Passes.Lift.SourceBits.segment]

theorem terminal_of_kind (x : Bit6) (kind : travelKind x = .terminal) : x = endSymbol := by
  have shape : x 0 = false ∧ x 1 = false ∧ x 2 = true ∧ x 3 = false ∧
      x 4 = false ∧ x 5 = false := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      cases h5 : x 5 <;> simp_all [travelKind,bKind,ite_eq_iff]
  rcases shape with ⟨h0,h1,h2,h3,h4,h5⟩
  calc
    x = make (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := (make_eta x).symm
    _ = endSymbol := by simp only [h0,h1,h2,h3,h4,h5,endSymbol]

theorem flag_of_kind (x : Bit6) (kind : travelKind x = .flag) :
    x = make true (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have h0 : x 0 = true := by
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      cases h5 : x 5 <;> simp_all [travelKind,bKind,ite_eq_iff]
  calc
    x = make (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := (make_eta x).symm
    _ = make true (x 1) (x 2) (x 3) (x 4) (x 5) := by rw [h0]

theorem nonbad_d00 (x : Bit6) (good : (sourceStep .d00 x).2 ≠ .bad) :
    tableRun (phi .d00) (bits x) = (bits (sourceStep .d00 x).1,phi (sourceStep .d00 x).2) := by
  by_cases kind : travelKind x = .digit
  · have micro := d00_digit (x 4)
    rw [← digit_of_kind x kind] at micro
    simpa [sourceStep,kind] using micro
  · exact False.elim (good (by simp [sourceStep,kind]))

theorem nonbad_d10 (x : Bit6) (good : (sourceStep .d10 x).2 ≠ .bad) :
    tableRun (phi .d10) (bits x) = (bits (sourceStep .d10 x).1,phi (sourceStep .d10 x).2) := by
  by_cases kind : travelKind x = .digit
  · have micro := d10_digit (x 4)
    rw [← digit_of_kind x kind] at micro
    cases value : x 4 <;> simpa [sourceStep,kind,value] using micro
  · exact False.elim (good (by simp [sourceStep,kind]))

theorem nonbad_d12 (x : Bit6) (good : (sourceStep .d12 x).2 ≠ .bad) :
    tableRun (phi .d12) (bits x) = (bits (sourceStep .d12 x).1,phi (sourceStep .d12 x).2) := by
  by_cases valid : travelKind x = .digit ∧ x 4 = true
  · have packed : x = digit true := by simpa only [valid.2] using digit_of_kind x valid.1
    have micro := d12_digit
    rw [← packed] at micro
    simpa [sourceStep,valid] using micro
  · exact False.elim (good (by simp [sourceStep,valid]))

theorem nonbad_pre (turn : Turn) (count : Fin turn.target) (x : Bit6)
    (good : (sourceStep (.pre turn count) x).2 ≠ .bad) :
    tableRun (phi (.pre turn count)) (bits x) =
      (bits (sourceStep (.pre turn count) x).1,phi (sourceStep (.pre turn count) x).2) := by
  cases kind : travelKind x
  case bit =>
    have micro := pre_bit (remaining turn count) (x 4)
    rw [← bit_of_kind x kind] at micro
    simpa [sourceStep,kind,phi_pre] using micro
  case sep =>
    by_cases star : x 4 = true
    · exact False.elim (good (by simp [sourceStep,kind,star]))
    · have unstarred : x 4 = false := by cases value : x 4 <;> simp_all
      have packed : x = separator false := by simpa only [unstarred] using sep_of_kind x kind
      by_cases hit : count.val + 1 = turn.target
      · have distance : remaining turn count = 0 := by
          apply Fin.ext
          exact (hit_iff_remaining_zero turn count).mp hit
        have micro := pre_sep_hit
        rw [← distance,← packed] at micro
        simpa [sourceStep,kind,unstarred,hit,phi_pre] using micro
      · have nextBound : count.val + 1 < turn.target := by
          have bound := count.isLt
          omega
        have positive : 0 < (remaining turn count).val := by
          have ne : (remaining turn count).val ≠ 0 := by
            intro zero
            exact hit ((hit_iff_remaining_zero turn count).mpr zero)
          omega
        have nextMap : phi (.pre turn ⟨count.val + 1,nextBound⟩) =
            preRow ⟨(remaining turn count).val - 1,by
              have bound := (remaining turn count).isLt
              omega⟩ := by
          rw [phi_pre]
          congr 1
        have micro := pre_sep_nonhit (remaining turn count) positive
        rw [← packed,← nextMap] at micro
        simpa [sourceStep,kind,unstarred,hit,phi_pre] using micro
  all_goals exact False.elim (good (by simp [sourceStep,kind]))

theorem nonbad_scan (position nonzero : Bool) (x : Bit6)
    (good : (sourceStep (.scan position nonzero) x).2 ≠ .bad) :
    tableRun (phi (.scan position nonzero)) (bits x) =
      (bits (sourceStep (.scan position nonzero) x).1,
        phi (sourceStep (.scan position nonzero) x).2) := by
  cases kind : travelKind x
  case bit =>
    have micro := scan_bit position nonzero (x 4)
    rw [← bit_of_kind x kind] at micro
    simpa [sourceStep,kind] using micro
  case sep =>
    have valid : position = false ∧ x 4 = false := by
      cases position <;> cases value : x 4 <;> simp_all [sourceStep,kind]
    rcases valid with ⟨rfl,unstarred⟩
    have packed : x = separator false := by simpa only [unstarred] using sep_of_kind x kind
    have micro := scan_separator nonzero
    rw [← packed] at micro
    simpa [sourceStep,kind,unstarred] using micro
  all_goals exact False.elim (good (by simp [sourceStep,kind]))

theorem nonbad_post (mode : Bool) (x : Bit6) (good : (sourceStep (.post mode) x).2 ≠ .bad) :
    tableRun (phi (.post mode)) (bits x) =
      (bits (sourceStep (.post mode) x).1,phi (sourceStep (.post mode) x).2) := by
  cases kind : travelKind x
  case bit =>
    have micro := post_bit mode (x 4)
    rw [← bit_of_kind x kind] at micro
    simpa [sourceStep,kind] using micro
  case sep =>
    by_cases star : x 4 = true
    · exact False.elim (good (by simp [sourceStep,kind,star]))
    · have unstarred : x 4 = false := by cases value : x 4 <;> simp_all
      have packed : x = separator false := by simpa only [unstarred] using sep_of_kind x kind
      have micro := post_separator mode
      rw [← packed] at micro
      simpa [sourceStep,kind,unstarred] using micro
  case terminal =>
    have micro := post_end mode
    rw [← terminal_of_kind x kind] at micro
    simpa [sourceStep,kind] using micro
  case record =>
    have micro := post_record mode (x 4) (x 5)
    rw [← record_of_kind x kind] at micro
    simpa [sourceStep,kind] using micro
  case segment =>
    have micro := post_segment mode (x 4)
    rw [← segment_of_kind x kind] at micro
    simpa [sourceStep,kind] using micro
  case digit =>
    have micro := post_digit mode (x 4)
    rw [← digit_of_kind x kind] at micro
    simpa [sourceStep,kind] using micro
  case flag =>
    have micro := post_flag mode (x 1) (x 2) (x 3) (x 4) (x 5)
    rw [← flag_of_kind x kind] at micro
    simpa [sourceStep,kind] using micro
  case bad => exact False.elim (good (by simp [sourceStep,kind]))

theorem nonbad_one_symbol (state : Boundary) (held : Nonfinal state) (x : Bit6)
    (good : (sourceStep state x).2 ≠ .bad) :
    tableRun (phi state) (bits x) = (bits (sourceStep state x).1,phi (sourceStep state x).2) := by
  cases state with
  | d00 => exact nonbad_d00 x good
  | d10 => exact nonbad_d10 x good
  | d12 => exact nonbad_d12 x good
  | pre turn count => exact nonbad_pre turn count x good
  | scan position nonzero => exact nonbad_scan position nonzero x good
  | post mode => exact nonbad_post mode x good
  | final mode => cases held
  | bad => cases held

/-- Only the final installed state is observed on rejected symbols. -/
def endRun (state : State) (input : List Bool) : State := (tableRun state input).2

theorem end_nil (state : State) : endRun state [] = state := rfl

theorem end_cons (state : State) (read : Bool) (input : List Bool) :
    endRun state (read :: input) = endRun (step state read) input := rfl

theorem end_append (state : State) (first last : List Bool) :
    endRun state (first ++ last) = endRun (endRun state first) last := by
  induction first generalizing state with
  | nil => rfl
  | cons read first ih => simpa only [List.cons_append,end_cons] using ih (step state read)

/-- The five shared dead-prefix rows, checked directly for an arbitrary
bit. These are facts about existing rows, not a replacement control map. -/
theorem dead7_step (read : Bool) : step (7 : State) read = 97 := by cases read <;> rfl

theorem dead97_step (read : Bool) : step (97 : State) read = 56 := by cases read <;> rfl

theorem dead56_step (read : Bool) : step (56 : State) read = 104 := by cases read <;> rfl

theorem dead104_step (read : Bool) : step (104 : State) read = 94 := by cases read <;> rfl

theorem dead94_step (read : Bool) : step (94 : State) read = 2 := by cases read <;> rfl

theorem pre_one (distance : Fin 11) : step (preRow distance) true = 7 := by
  fin_cases distance <;> rfl

theorem pre_zero_one (distance : Fin 11) : step (step (preRow distance) false) true = 97 := by
  fin_cases distance <;> rfl

theorem pre_zero_zero_one (distance : Fin 11) :
    step (step (step (preRow distance) false) false) true = 56 := by
  fin_cases distance <;> rfl

theorem pre_reject_one (distance : Fin 11) (a b c d e : Bool) :
    endRun (preRow distance) [true,a,b,c,d,e] = 2 := by
  simp only [end_cons,pre_one,dead7_step,dead97_step,dead56_step,dead104_step,dead94_step,end_nil]

theorem pre_reject_zero_one (distance : Fin 11) (a b c d : Bool) :
    endRun (preRow distance) [false,true,a,b,c,d] = 2 := by
  simp only [end_cons,pre_zero_one,dead97_step,dead56_step,dead104_step,dead94_step,end_nil]

theorem pre_reject_zero_zero_one (distance : Fin 11) (a b c : Bool) :
    endRun (preRow distance) [false,false,true,a,b,c] = 2 := by
  simp only [end_cons,pre_zero_zero_one,dead56_step,dead104_step,dead94_step,end_nil]

theorem pre_reject_bit_last (distance : Fin 11) (value : Bool) :
    endRun (preRow distance) [false,false,false,false,value,true] = 2 := by
  fin_cases distance <;> cases value <;> rfl

theorem pre_reject_sep_last (distance : Fin 11) :
    endRun (preRow distance) [false,false,false,true,false,true] = 2 := by
  fin_cases distance <;> rfl

theorem pre_star_prefix (distance : Fin 11) :
    endRun (preRow distance) [false,false,false,true,true] = 94 := by
  fin_cases distance <;> rfl

theorem pre_reject_sep_star (distance : Fin 11) (value : Bool) :
    endRun (preRow distance) [false,false,false,true,true,value] = 2 := by
  change endRun (preRow distance) ([false,false,false,true,true] ++ [value]) = 2
  rw [end_append,pre_star_prefix]
  simp only [end_cons,dead94_step,end_nil]

/-- A short-prefix proof for all rejected PRE inputs. Only the BIT/S
suffix branches inspect the final checksum; no full-symbol census occurs. -/
theorem pre_rejected (distance : Fin 11) (x : Bit6)
    (bad : (travelKind x ≠ .bit ∧ travelKind x ≠ .sep) ∨
      (travelKind x = .sep ∧ x 4 = true)) :
    (tableRun (preRow distance) (bits x)).2 = phi .bad := by
  change endRun (preRow distance) (bits x) = (2 : State)
  cases h0 : x 0
  case true =>
    simpa only [bits,h0] using pre_reject_one distance (x 1) (x 2) (x 3) (x 4) (x 5)
  case false =>
    cases h1 : x 1
    case true =>
      simpa only [bits,h0,h1] using pre_reject_zero_one distance (x 2) (x 3) (x 4) (x 5)
    case false =>
      cases h2 : x 2
      case true =>
        simpa only [bits,h0,h1,h2] using pre_reject_zero_zero_one distance (x 3) (x 4) (x 5)
      case false =>
        cases h5 : x 5
        case true =>
          cases h3 : x 3
          case false =>
            simpa only [bits,h0,h1,h2,h3,h5] using pre_reject_bit_last distance (x 4)
          case true =>
            cases h4 : x 4
            case false =>
              simpa only [bits,h0,h1,h2,h3,h4,h5] using pre_reject_sep_last distance
            case true =>
              simpa only [bits,h0,h1,h2,h3,h4,h5] using pre_reject_sep_star distance true
        case false =>
          cases h3 : x 3
          case false =>
            have kind : travelKind x = .bit := by simp [travelKind,h0,h1,h2,h3,h5]
            rcases bad with ⟨notBit,_⟩ | ⟨sep,_⟩
            · exact False.elim (notBit kind)
            · simp [kind] at sep
          case true =>
            have kind : travelKind x = .sep := by simp [travelKind,h0,h1,h2,h3,h5]
            have h4 : x 4 = true := by
              rcases bad with ⟨_,notSep⟩ | ⟨_,star⟩
              · exact False.elim (notSep kind)
              · exact star
            simpa only [bits,h0,h1,h2,h3,h4,h5] using pre_reject_sep_star distance false

theorem rejected_pre (turn : Turn) (count : Fin turn.target) (x : Bit6)
    (failed : (sourceStep (.pre turn count) x).2 = .bad) :
    (tableRun (phi (.pre turn count)) (bits x)).2 = phi .bad := by
  have bad : (travelKind x ≠ .bit ∧ travelKind x ≠ .sep) ∨
      (travelKind x = .sep ∧ x 4 = true) := by
    by_cases bitKind : travelKind x = .bit
    · simp [sourceStep,bitKind] at failed
    · by_cases sepKind : travelKind x = .sep
      · right
        refine ⟨sepKind,?_⟩
        cases value : x 4
        case true => rfl
        case false =>
          simp only [sourceStep,sepKind,value,Bool.false_eq_true,↓reduceIte] at failed
          split_ifs at failed <;> cases failed
      · exact Or.inl ⟨bitKind,sepKind⟩
  simpa only [phi_pre] using pre_rejected (remaining turn count) x bad

/-- The three digit-reader roots share rejected lexical prefixes. Their
six-bit checksum leaves are checked only after the valid DIGIT prefix. -/
theorem digit_kind_rejected (state : Boundary)
    (stage : state = .d00 ∨ state = .d10 ∨ state = .d12)
    (x : Bit6) (bad : travelKind x ≠ .digit) :
    (tableRun (phi state) (bits x)).2 = phi .bad := by
  have one : step (phi state) true = 7 := by rcases stage with rfl | rfl | rfl <;> rfl
  have zero_zero : endRun (phi state) [false,false] = 97 := by
    rcases stage with rfl | rfl | rfl <;> rfl
  have zero_one_one : endRun (phi state) [false,true,true] = 56 := by
    rcases stage with rfl | rfl | rfl <;> rfl
  have zero_one_zero_zero : endRun (phi state) [false,true,false,false] = 104 := by
    rcases stage with rfl | rfl | rfl <;> rfl
  have checksum (value : Bool) :
      endRun (phi state) [false,true,false,true,value,true] = 2 := by
    rcases stage with rfl | rfl | rfl <;> cases value <;> rfl
  change endRun (phi state) (bits x) = (2 : State)
  cases h0 : x 0
  case true =>
    simp only [bits,h0,end_cons,one,dead7_step,dead97_step,dead56_step,
      dead104_step,dead94_step,end_nil]
  case false =>
    cases h1 : x 1
    case false =>
      simp only [bits,h0,h1]
      change endRun (phi state) ([false,false] ++ [x 2,x 3,x 4,x 5]) = 2
      rw [end_append,zero_zero]
      simp only [end_cons,dead97_step,dead56_step,dead104_step,dead94_step,end_nil]
    case true =>
      cases h2 : x 2
      case true =>
        simp only [bits,h0,h1,h2]
        change endRun (phi state) ([false,true,true] ++ [x 3,x 4,x 5]) = 2
        rw [end_append,zero_one_one]
        simp only [end_cons,dead56_step,dead104_step,dead94_step,end_nil]
      case false =>
        cases h3 : x 3
        case false =>
          simp only [bits,h0,h1,h2,h3]
          change endRun (phi state) ([false,true,false,false] ++ [x 4,x 5]) = 2
          rw [end_append,zero_one_zero_zero]
          simp only [end_cons,dead104_step,dead94_step,end_nil]
        case true =>
          cases h5 : x 5
          case true => simpa only [bits,h0,h1,h2,h3,h5] using checksum (x 4)
          case false => exact False.elim (bad (by simp [travelKind,bKind,h0,h1,h2,h3,h5]))

theorem rejected_d00 (x : Bit6) (failed : (sourceStep .d00 x).2 = .bad) :
    (tableRun (phi .d00) (bits x)).2 = phi .bad := by
  apply digit_kind_rejected .d00 (Or.inl rfl) x
  intro kind
  cases value : x 4 <;> simp [sourceStep,kind,value] at failed

theorem rejected_d10 (x : Bit6) (failed : (sourceStep .d10 x).2 = .bad) :
    (tableRun (phi .d10) (bits x)).2 = phi .bad := by
  apply digit_kind_rejected .d10 (Or.inr (Or.inl rfl)) x
  intro kind
  cases value : x 4 <;> simp [sourceStep,kind,value] at failed

/-- The otherwise well-formed digit zero encodes forbidden turn 2 at D12. -/
theorem d12_digit_zero_rejected :
    (tableRun (phi .d12) (bits (digit false))).2 = phi .bad := rfl

theorem rejected_d12 (x : Bit6) (failed : (sourceStep .d12 x).2 = .bad) :
    (tableRun (phi .d12) (bits x)).2 = phi .bad := by
  by_cases kind : travelKind x = .digit
  · cases value : x 4
    case true => simp [sourceStep,kind,value] at failed
    case false =>
      have packed : x = digit false := by simpa only [value] using digit_of_kind x kind
      rw [packed]
      exact d12_digit_zero_rejected
  · exact digit_kind_rejected .d12 (Or.inr (Or.inr rfl)) x kind

/-- SCAN has the same rejected initial prefixes as PRE, but its separator
suffix also checks the exact two-bit-cell phase. -/
theorem scan_rejected (position nonzero : Bool) (x : Bit6)
    (bad : (travelKind x ≠ .bit ∧ travelKind x ≠ .sep) ∨
      (travelKind x = .sep ∧ (position || x 4) = true)) :
    (tableRun (phi (.scan position nonzero)) (bits x)).2 = phi .bad := by
  have one : step (phi (.scan position nonzero)) true = 7 := by
    cases position <;> cases nonzero <;> rfl
  have zero_one : step (step (phi (.scan position nonzero)) false) true = 97 := by
    cases position <;> cases nonzero <;> rfl
  have zero_zero_one :
      step (step (step (phi (.scan position nonzero)) false) false) true = 56 := by
    cases position <;> cases nonzero <;> rfl
  have bit_checksum (value : Bool) :
      endRun (phi (.scan position nonzero)) [false,false,false,false,value,true] = 2 := by
    cases position <;> cases nonzero <;> cases value <;> rfl
  have sep_checksum (value : Bool) :
      endRun (phi (.scan position nonzero)) [false,false,false,true,value,true] = 2 := by
    cases position <;> cases nonzero <;> cases value <;> rfl
  have sep_guard (value : Bool) (reject : (position || value) = true) :
      endRun (phi (.scan position nonzero)) [false,false,false,true,value,false] = 2 := by
    cases position <;> cases nonzero <;> cases value <;> first | rfl | cases reject
  change endRun (phi (.scan position nonzero)) (bits x) = (2 : State)
  cases h0 : x 0
  case true =>
    simp only [bits,h0,end_cons,one,dead7_step,dead97_step,dead56_step,
      dead104_step,dead94_step,end_nil]
  case false =>
    cases h1 : x 1
    case true =>
      simp only [bits,h0,h1,end_cons,zero_one,dead97_step,dead56_step,
        dead104_step,dead94_step,end_nil]
    case false =>
      cases h2 : x 2
      case true =>
        simp only [bits,h0,h1,h2,end_cons,zero_zero_one,dead56_step,
          dead104_step,dead94_step,end_nil]
      case false =>
        cases h5 : x 5
        case true =>
          cases h3 : x 3
          case false => simpa only [bits,h0,h1,h2,h3,h5] using bit_checksum (x 4)
          case true => simpa only [bits,h0,h1,h2,h3,h5] using sep_checksum (x 4)
        case false =>
          cases h3 : x 3
          case false =>
            have kind : travelKind x = .bit := by simp [travelKind,h0,h1,h2,h3,h5]
            rcases bad with ⟨notBit,_⟩ | ⟨sep,_⟩
            · exact False.elim (notBit kind)
            · simp [kind] at sep
          case true =>
            have kind : travelKind x = .sep := by simp [travelKind,h0,h1,h2,h3,h5]
            have reject : (position || x 4) = true := by
              rcases bad with ⟨_,notSep⟩ | ⟨_,guard⟩
              · exact False.elim (notSep kind)
              · exact guard
            simpa only [bits,h0,h1,h2,h3,h5] using sep_guard (x 4) reject

theorem rejected_scan (position nonzero : Bool) (x : Bit6)
    (failed : (sourceStep (.scan position nonzero) x).2 = .bad) :
    (tableRun (phi (.scan position nonzero)) (bits x)).2 = phi .bad := by
  apply scan_rejected position nonzero x
  by_cases bitKind : travelKind x = .bit
  · simp [sourceStep,bitKind] at failed
  · by_cases sepKind : travelKind x = .sep
    · right
      refine ⟨sepKind,?_⟩
      cases guard : (position || x 4)
      case true => rfl
      case false => simp [sourceStep,sepKind,guard] at failed
    · exact Or.inl ⟨bitKind,sepKind⟩

/-- The visited row after a leading zero and three further source bits.
Six shared prefix families suffice; this is not a replacement controller. -/
def postRow4 (mode b1 b2 b3 : Bool) : State :=
  if b1 then
    if b2 then 104 else if mode then 81 else 131
  else if b2 then
    if b3 then (if mode then 63 else 99) else if mode then 20 else 87
  else if b3 then
    if mode then 31 else 67
  else if mode then 81 else 131

theorem post_prefix4 (mode b1 b2 b3 : Bool) :
    endRun (phi (.post mode)) [false,b1,b2,b3] = postRow4 mode b1 b2 b3 := by
  cases mode <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- BIT, SEG and DIGIT share the same malformed-checksum suffix. -/
theorem post_bad_last (mode value : Bool) :
    endRun (if mode then (81 : State) else 131) [value,true] = 2 := by
  cases mode <;> cases value <;> rfl

theorem post_star_sep (mode last : Bool) :
    endRun (if mode then (31 : State) else 67) [true,last] = 2 := by
  cases mode <;> cases last <;> rfl

theorem post_bad_sep_last (mode : Bool) :
    endRun (if mode then (31 : State) else 67) [false,true] = 2 := by
  cases mode <;> rfl

theorem post_bad_end_payload (mode last : Bool) :
    endRun (if mode then (20 : State) else 87) [true,last] = 2 := by
  cases mode <;> cases last <;> rfl

theorem post_bad_end_last (mode : Bool) :
    endRun (if mode then (20 : State) else 87) [false,true] = 2 := by
  cases mode <;> rfl

theorem post_unused_suffix (value last : Bool) :
    endRun (104 : State) [value,last] = 2 := by
  simp only [end_cons,dead104_step,dead94_step,end_nil]

/-- POST rejects only malformed source kinds or starred S. Every
leading-one flag, including a true final payload bit, is outside this
hypothesis. Failed outputs are deliberately unconstrained. -/
theorem post_rejected (mode : Bool) (x : Bit6)
    (bad : travelKind x = .bad ∨ (travelKind x = .sep ∧ x 4 = true)) :
    (tableRun (phi (.post mode)) (bits x)).2 = phi .bad := by
  have h0 : x 0 = false := by
    cases hz : x 0
    case false => rfl
    case true =>
      rcases bad with failed | ⟨sep,_⟩
      · simp [travelKind,hz] at failed
      · simp [travelKind,hz] at sep
  have prefix4 : endRun (phi (.post mode)) (bits x) =
      endRun (postRow4 mode (x 1) (x 2) (x 3)) [x 4,x 5] := by
    calc
      _ = endRun (phi (.post mode)) ([false,x 1,x 2,x 3] ++ [x 4,x 5]) := by
        simp only [bits,h0,List.cons_append,List.nil_append]
      _ = endRun (endRun (phi (.post mode)) [false,x 1,x 2,x 3]) [x 4,x 5] :=
        end_append _ _ _
      _ = _ := by rw [post_prefix4]
  change endRun (phi (.post mode)) (bits x) = (2 : State)
  rw [prefix4]
  cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3
  · have h5 : x 5 = true := by
      cases last : x 5 <;> simp_all [travelKind,bKind]
    simpa [postRow4,h1,h2,h3,h5] using post_bad_last mode (x 4)
  · by_cases h4 : x 4 = true
    · simpa [postRow4,h1,h2,h3,h4] using post_star_sep mode (x 5)
    · have h4zero : x 4 = false := by cases value : x 4 <;> simp_all
      have h5 : x 5 = true := by
        cases last : x 5 <;> simp_all [travelKind,bKind]
      simpa [postRow4,h1,h2,h3,h4zero,h5] using post_bad_sep_last mode
  · by_cases h4 : x 4 = true
    · simpa [postRow4,h1,h2,h3,h4] using post_bad_end_payload mode (x 5)
    · have h4zero : x 4 = false := by cases value : x 4 <;> simp_all
      have h5 : x 5 = true := by
        cases last : x 5 <;> simp_all [travelKind,bKind]
      simpa [postRow4,h1,h2,h3,h4zero,h5] using post_bad_end_last mode
  · have kind : travelKind x = .record := by simp [travelKind,bKind,h0,h1,h2,h3]
    rcases bad with failed | ⟨sep,_⟩
    · simp [kind] at failed
    · simp [kind] at sep
  · have h5 : x 5 = true := by
      cases last : x 5 <;> simp_all [travelKind,bKind]
    simpa [postRow4,h1,h2,h3,h5] using post_bad_last mode (x 4)
  · have h5 : x 5 = true := by
      cases last : x 5 <;> simp_all [travelKind,bKind]
    simpa [postRow4,h1,h2,h3,h5] using post_bad_last mode (x 4)
  · simpa [postRow4,h1,h2,h3] using post_unused_suffix (x 4) (x 5)
  · simpa [postRow4,h1,h2,h3] using post_unused_suffix (x 4) (x 5)

theorem rejected_post (mode : Bool) (x : Bit6)
    (failed : (sourceStep (.post mode) x).2 = .bad) :
    (tableRun (phi (.post mode)) (bits x)).2 = phi .bad := by
  apply post_rejected mode x
  cases kind : travelKind x
  case bad => exact Or.inl rfl
  case sep =>
    right
    refine ⟨rfl,?_⟩
    cases value : x 4
    case true => rfl
    case false => simp [sourceStep,kind,value] at failed
  all_goals simp [sourceStep,kind] at failed

/-- Every failing nonfinal source step reaches the installed bad receipt.
This statement observes no output bits. -/
theorem rejected_one_symbol (state : Boundary) (held : Nonfinal state) (x : Bit6)
    (failed : (sourceStep state x).2 = .bad) :
    (tableRun (phi state) (bits x)).2 = phi .bad := by
  cases state with
  | d00 => exact rejected_d00 x failed
  | d10 => exact rejected_d10 x failed
  | d12 => exact rejected_d12 x failed
  | pre turn count => exact rejected_pre turn count x failed
  | scan position nonzero => exact rejected_scan position nonzero x failed
  | post mode => exact rejected_post mode x failed
  | final mode => cases held
  | bad => cases held

/-- The literal installed LIFT_1 table realizes the paper's complete
27-state nonfinal map and three absorbing receipts. -/
theorem codebook : Codebook := by
  refine ⟨header_facts,?_,?_,receipt_keys⟩
  · intro state held input
    exact ⟨nonbad_one_symbol state held input,rejected_one_symbol state held input⟩
  · intro state held input
    exact absorbing_run state held (bits input)

end Tile.Construction.Passes.Lift.LftCodebook


