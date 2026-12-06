-- Prove2me | solution 1 for Tile.Construction.Travel.TrvCodebook.codebook
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:45:03.901623+00:00
-- url     : https://prove2.me/submissions/834ecea5-9f0d-4524-8a4e-d87817944bd3

import Definitions.hex_62.hex_71.Def_Tile_Construction_Travel_TrvCodebook
import Mathlib.Data.Nat.Size
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Travel.RouteOK
section

set_option autoImplicit false

namespace Tile.Construction.Travel.RouteOK

open Tile.Construction.Travel.TrvKey

open Tile.Construction.Travel.TrvControl (State written step finalKey initial FinalKey)

@[simp] theorem kind_bitS (v : Bool) : kind (bitS v) = .bit := by cases v <;> rfl

@[simp] theorem kind_sS (m : Bool) : kind (sS m) = .S := by cases m <;> rfl

end Tile.Construction.Travel.RouteOK



end

-- source: Tile.Construction.Travel.TrvCodebook
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvCodebook

open Tile.Construction.Travel.RouteOK

open Tile.Construction.Travel.TrvKey

open Tile.Construction.Travel.TrvControl (State written step finalKey initial)

/-- Literal symbol-kind grammar; this uses only the six fixed Bool fields. -/
theorem kind_bit_eq (symbol : Sym) (h : kind symbol = .bit) :
    symbol = bitS symbol.a4 := by
  cases symbol with
  | mk a b c d e f =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp_all [kind,b2kind,bitS]

theorem kind_separator_eq (symbol : Sym) (h : kind symbol = .S) :
    symbol = sS symbol.a4 := by
  cases symbol with
  | mk a b c d e f =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp_all [kind,b2kind,sS]

theorem kind_d_eq (symbol : Sym) (h : kind symbol = .D) :
    symbol = dS symbol.a4 := by
  cases symbol with
  | mk a b c d e f =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp_all [kind,b2kind,dS]

/-- Two actual header row calculations. -/
theorem header (mode : Mode) :
    written (initial mode) true = true ∧ step (initial mode) true = phi (.d mode false) := by
  cases mode <;> constructor <;> rfl

/-- The eleven final rows echo one bit and retain the same row. -/
theorem final_written (key : Key) (bit : Bool) : written (finalRow key) bit = bit := by
  cases key <;> cases bit <;> rfl

theorem final_step (key : Key) (bit : Bool) : step (finalRow key) bit = finalRow key := by
  cases key <;> cases bit <;> rfl

theorem final_key (key : Key) : finalKey (phi (.fin key)) = some (.live key) := by
  cases key <;> rfl

/-- Absorbing source finals commute for arbitrary bit lists. This derives
all final-symbol equations from the one-bit row facts, without a symbol census. -/
theorem final_run (key : Key) (bits : List Bool) :
    tRun (finalRow key) bits = (bits,finalRow key) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [tRun,final_written,final_step,ih]

/-- The D-prefix source accepts exactly D symbols; the flag is the only
source control retained between the two D inputs. -/
theorem d_symbol (mode : Mode) (seen : Bool) (symbol : Sym)
    (good : (stepQ (.d mode seen) symbol).2 ≠ .bad) :
    tRun (phi (.d mode seen)) symbol.bits =
      ((stepQ (.d mode seen) symbol).1.bits,phi (stepQ (.d mode seen) symbol).2) := by
  have hd : kind symbol = .D := by
    by_contra h
    simp [stepQ,h] at good
  have hs := kind_d_eq symbol hd
  rw [hs]
  cases mode <;> cases seen <;> cases symbol.a4 <;> rfl

/-- Nonfailing source steps preserve the finite counter bounds and the
three actual scan programs. No table row is used in this induction step. -/
theorem domain_step (state : Q) (symbol : Sym) (domain : Domain state)
    (good : (stepQ state symbol).2 ≠ .bad) : Domain (stepQ state symbol).2 := by
  cases state with
  | d mode seen =>
    cases seen <;> by_cases hk : kind symbol = .D <;>
      simp_all [Domain,stepQ,hk]
  | pre mode count =>
    cases mode <;> cases hk : kind symbol <;> cases hb : symbol.a4 <;>
      simp_all [Domain,stepQ,hk,hb]
    all_goals (try split_ifs at *) <;> simp_all [Domain] <;> omega
  | dec index borrow position nonzero =>
    cases borrow <;> cases position <;> cases nonzero <;>
      cases hk : kind symbol <;> cases hb : symbol.a4 <;>
      simp_all [Domain,stepQ,hk,hb]
  | term index position =>
    cases hp : prog index with
    | none =>
      cases position <;> cases hk : kind symbol <;> cases hb : symbol.a4 <;>
        simp_all [Domain,stepQ,hp,hk,hb]
    | some program =>
      cases program <;> cases position <;> cases hk : kind symbol <;> cases hb : symbol.a4 <;>
        simp_all [Domain,stepQ,hp,hk,hb,PK.isTdn]
  | scan program position nonzero =>
    cases program <;> cases position <;> cases nonzero <;>
      cases hk : kind symbol <;> cases hb : symbol.a4 <;>
      simp_all [Domain,stepQ,hk,hb]
  | post key =>
    cases hk : kind symbol <;> cases hb : symbol.a4 <;> simp_all [Domain,stepQ,hk,hb]
  | fin key => trivial
  | bad => exact domain.elim

theorem reach_domain {state : Q} (reachable : Reach state) : Domain state := by
  induction reachable with
  | start mode => trivial
  | next symbol reachable good ih => exact domain_step _ symbol ih good

/-- A good prefix-state input is a BIT or separator. The sixteen source
counts select exactly the printed pre-map entries; no installed state
space is enumerated. The overflow separator has no good successor. -/
theorem pre_symbol (mode : Mode) (count : Nat) (bound : count ≤ 15) (symbol : Sym)
    (good : (stepQ (.pre mode count) symbol).2 ≠ .bad) :
    tRun (phi (.pre mode count)) symbol.bits =
      ((stepQ (.pre mode count) symbol).1.bits,phi (stepQ (.pre mode count) symbol).2) := by
  have kinds : kind symbol = .bit ∨ kind symbol = .S := by
    cases hk : kind symbol <;> simp_all [stepQ,hk]
  rcases kinds with bit | separator
  · have hs := kind_bit_eq symbol bit
    rw [hs]
    interval_cases count <;> cases mode <;> cases symbol.a4 <;> rfl
  · have hs := kind_separator_eq symbol separator
    rw [hs] at good ⊢
    interval_cases count <;> cases mode <;> cases hb : symbol.a4 <;>
      first | rfl | simp [stepQ,hb] at good

/-- The decrement table image is independent of index. Only the stored
borrow, pair position, nonzero flag, and canonical input bit are consulted. -/
theorem dec_symbol (index : Nat) (borrow position nonzero : Bool) (symbol : Sym)
    (good : (stepQ (.dec index borrow position nonzero) symbol).2 ≠ .bad) :
    tRun (phi (.dec index borrow position nonzero)) symbol.bits =
      ((stepQ (.dec index borrow position nonzero) symbol).1.bits,
        phi (stepQ (.dec index borrow position nonzero) symbol).2) := by
  have kinds : kind symbol = .bit ∨ kind symbol = .S := by
    cases hk : kind symbol <;> simp_all [stepQ,hk]
  rcases kinds with bit | separator
  · have hs := kind_bit_eq symbol bit
    rw [hs]
    cases borrow <;> cases position <;> cases nonzero <;> cases symbol.a4 <;>
      simp only [stepQ,kind_bitS,bitS_a4,phi,decRow,Bool.not_false,Bool.not_true,
        Bool.false_and,Bool.true_and,Bool.and_false,Bool.and_true,
        Bool.false_or,Bool.true_or,Bool.or_false,Bool.or_true,↓reduceIte] <;> rfl
  · have hs := kind_separator_eq symbol separator
    rw [hs] at good ⊢
    cases borrow <;> cases position <;> cases nonzero <;> cases hb : symbol.a4 <;>
      simp [stepQ,hb] at good
    all_goals
      simp only [stepQ,kind_sS,sS_a4,hb,phi,decRow,postRow,
        Bool.false_or,Bool.true_or,Bool.or_false,Bool.or_true,↓reduceIte]
      rfl

/-- Termination consults prog(index), rather than the index itself.
The seven program cases are the printed program-dependent row pairs. -/
theorem term_symbol (index : Nat) (position : Bool) (symbol : Sym)
    (good : (stepQ (.term index position) symbol).2 ≠ .bad) :
    tRun (phi (.term index position)) symbol.bits =
      ((stepQ (.term index position) symbol).1.bits,
        phi (stepQ (.term index position) symbol).2) := by
  have kinds : kind symbol = .bit ∨ kind symbol = .S := by
    cases hk : kind symbol <;> simp_all [stepQ,hk]
  rcases kinds with bit | separator
  · have hs := kind_bit_eq symbol bit
    rw [hs] at good ⊢
    have zero : (position && symbol.a4) = false := by
      cases position <;> cases hb : symbol.a4 <;>
        first | rfl | exact False.elim (good (by rw [hb]; rfl))
    have sourceStep : stepQ (.term index position) (bitS symbol.a4) =
        (bitS symbol.a4,.term index (!position)) := by simp [stepQ,zero]
    rw [sourceStep]
    change tRun (termRow (prog index) position) (bitS symbol.a4).bits =
      ((bitS symbol.a4).bits,termRow (prog index) (!position))
    cases hp : prog index with
    | none =>
      cases position <;> cases hb : symbol.a4 <;> simp [hb] at zero <;>
        simp only [termRow,Bool.not_false,Bool.not_true] <;> rfl
    | some program =>
      cases program <;> cases position <;> cases hb : symbol.a4 <;> simp [hb] at zero <;>
        simp only [termRow,Bool.not_false,Bool.not_true] <;> rfl
  · have hs := kind_separator_eq symbol separator
    rw [hs] at good ⊢
    cases position <;> cases hb : symbol.a4 <;> simp [stepQ,hb] at good
    all_goals
      simp only [stepQ,kind_sS,sS_a4,hb,phi,Bool.false_or,↓reduceIte]
      cases hp : prog index with
      | none => simp [hp] at good
      | some program =>
        cases program <;> simp only [PK.isTdn,exitKey,phi,scanRow,postRow,termRow,
                            ↓reduceIte] <;> rfl

/-- Only n/dly/tdm are actual scan programs. Each valid input is a
canonical BIT or separator, with all source flag values retained. -/
theorem scan_symbol (program : PK) (position nonzero : Bool)
    (live : program = .n ∨ program = .dly ∨ program = .tdm) (symbol : Sym)
    (good : (stepQ (.scan program position nonzero) symbol).2 ≠ .bad) :
    tRun (phi (.scan program position nonzero)) symbol.bits =
      ((stepQ (.scan program position nonzero) symbol).1.bits,
        phi (stepQ (.scan program position nonzero) symbol).2) := by
  have kinds : kind symbol = .bit ∨ kind symbol = .S := by
    cases hk : kind symbol <;> simp_all [stepQ,hk]
  rcases kinds with bit | separator
  · have hs := kind_bit_eq symbol bit
    rw [hs]
    rcases live with rfl | rfl | rfl <;>
      cases position <;> cases nonzero <;> cases symbol.a4 <;>
      simp only [stepQ,kind_bitS,bitS_a4,phi,scanRow,Bool.not_false,Bool.not_true,
        Bool.false_and,Bool.true_and,Bool.and_false,Bool.and_true,
        Bool.false_or,Bool.true_or,Bool.or_false,Bool.or_true,↓reduceIte] <;> rfl
  · have hs := kind_separator_eq symbol separator
    rw [hs] at good ⊢
    rcases live with rfl | rfl | rfl <;>
      cases position <;> cases nonzero <;> cases hb : symbol.a4 <;>
      simp [stepQ,hb] at good
    all_goals
      simp only [stepQ,kind_sS,sS_a4,hb,phi,scanRow,exitKey,postRow,↓reduceIte]
      rfl

/-- The copied suffix accepts every nonbad source-symbol pattern, including
flags with arbitrary payload bits. These are fixed Bool grammar cases at
one source post constructor, never cases over installed controller states. -/
theorem post_symbol (key : Key) (symbol : Sym)
    (good : (stepQ (.post key) symbol).2 ≠ .bad) :
    tRun (phi (.post key)) symbol.bits =
      ((stepQ (.post key) symbol).1.bits,phi (stepQ (.post key) symbol).2) := by
  cases symbol with
  | mk a b c d e f =>
    cases key <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp [stepQ,kind,b2kind] at good <;> rfl

/-- The exact existing Reach quantifier is discharged by its source
invariant; only the printed map and direct source-family equations enter. -/
theorem symbol (state : Q) (input : Sym) (reachable : Reach state)
    (good : (stepQ state input).2 ≠ .bad) :
    tRun (phi state) input.bits = ((stepQ state input).1.bits,phi (stepQ state input).2) := by
  have domain := reach_domain reachable
  cases state with
  | d mode seen => exact d_symbol mode seen input good
  | pre mode count => exact pre_symbol mode count domain input good
  | dec index borrow position nonzero => exact dec_symbol index borrow position nonzero input good
  | term index position => exact term_symbol index position input good
  | scan program position nonzero => exact scan_symbol program position nonzero domain input good
  | post key => exact post_symbol key input good
  | fin key => exact final_run key input.bits
  | bad => exact domain.elim

/-- C13(c), with the paper's fixed witness and the unchanged installed
controller. No codebook premise, activation restriction or fresh data remain. -/
theorem codebook_proof : TrvCodebook := ⟨phi,header,symbol,final_key⟩

end Tile.Construction.Travel.TrvCodebook



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Travel in
open Tile.Construction.Travel.TrvCodebook in
open Tile.Construction.Travel.RouteOK in
open Tile.Construction.Travel.TrvKey in
open Tile.Construction.Travel.TrvControl (State written step finalKey initial) in
theorem solution :
    TrvCodebook :=
  @Tile.Construction.Travel.TrvCodebook.codebook_proof
end
