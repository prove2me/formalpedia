-- Prove2me | Definitions.hex_c3.hex_4f.Def_Tile_Construction_Travel_RouteOK
-- name    : Tile_Construction_Travel_RouteOK
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:32:09.818105+00:00
-- url     : https://prove2.me/theorems/c34ffa18-5c30-4e78-8d53-188122bb5097
-- title:
--   Tile.Construction.Travel.RouteOK
-- statement:
--   The route keys of a TRAVEL leg.
--
--   Definition layer of module `Tile.Construction.Travel.RouteOK` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/RouteOK.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_48.hex_7c.Def_Tile_Construction_Travel_TrvControl
import Mathlib.Data.Nat.Size
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Travel.RouteOK

open Tile.Construction.Travel.TrvKey

open Tile.Construction.Travel.TrvControl (State written step finalKey initial FinalKey)

/-- A 6-bit symbol `(s[0], …, s[5])`, read in this order. -/
structure Sym where
  a0 : Bool
  a1 : Bool
  a2 : Bool
  a3 : Bool
  a4 : Bool
  a5 : Bool
  deriving DecidableEq, Repr

/-- The bits of a symbol, in reading order. -/
def Sym.bits (s : Sym) : List Bool := [s.a0, s.a1, s.a2, s.a3, s.a4, s.a5]

/-- `trv.BIT(v) = (0,0,0,0,v,0)`. -/
def bitS (v : Bool) : Sym := ⟨false, false, false, false, v, false⟩

/-- `trv.S(m) = (0,0,0,1,m,0)`; `m = 1` is the star. -/
def sS (m : Bool) : Sym := ⟨false, false, false, true, m, false⟩

/-- `b2.E = (0,0,1,0,0,0)`. -/
def eS : Sym := ⟨false, false, true, false, false, false⟩

/-- `b2.D(x) = (0,1,0,1,x,0)`. -/
def dS (x : Bool) : Sym := ⟨false, true, false, true, x, false⟩

/-- Symbol kinds. -/
inductive Kind
  | flag | bit | S | E | B | SEG | D | bad
  deriving DecidableEq, Repr

/-- `b2.kind` on symbols with `s[0] = 0`. -/
def b2kind (s : Sym) : Kind :=
  let k : Kind := match s.a1, s.a2, s.a3 with
    | false, true, false => .E
    | false, true, true => .B
    | true, false, false => .SEG
    | true, false, true => .D
    | _, _, _ => .bad
  if (k = .E ∨ k = .SEG ∨ k = .D) ∧ s.a5 = true then .bad
  else if k = .E ∧ s.a4 = true then .bad else k

/-- `trv.kind`. -/
def kind (s : Sym) : Kind :=
  if s.a0 then .flag
  else if !s.a1 && !s.a2 && !s.a3 then (if s.a5 then .bad else .bit)
  else if !s.a1 && !s.a2 && s.a3 then (if s.a5 then .bad else .S)
  else b2kind s

@[simp] theorem kind_eS : kind eS = .E := rfl

@[simp] theorem bitS_a4 (v : Bool) : (bitS v).a4 = v := rfl

@[simp] theorem sS_a4 (m : Bool) : (sS m).a4 = m := rfl

/-- The program keys of `PROGRAM4`. -/
inductive PK
  | n | dly | tdm | tdn0 | tdn1 | tdn3
  deriving DecidableEq, Repr

/-- `PROGRAM4[blk_g(idx)]`: counter `idx = 1 … 15` is `(block, g)` with
blocks `0, 1, 3` of five counters. -/
def prog : ℕ → Option PK
  | 1 => some .n
  | 2 => some .tdn0
  | 6 => some .dly
  | 7 => some .n
  | 8 => some .tdn1
  | 11 => some .dly
  | 12 => some .tdm
  | 13 => some .dly
  | 14 => some .n
  | 15 => some .tdn3
  | _ => none

/-- `startswith("TRVtdn")`. -/
def PK.isTdn : PK → Bool
  | .tdn0 | .tdn1 | .tdn3 => true
  | _ => false

/-- The exit key: `key + ("D" if nz else "T")`, or the TDN key. -/
def exitKey : PK → Bool → Key
  | .n, nz => if nz then .nextD else .nextT
  | .dly, nz => if nz then .delayD else .delayT
  | .tdm, nz => if nz then .tdmD else .tdmT
  | .tdn0, _ => .tdn0
  | .tdn1, _ => .tdn1
  | .tdn3, _ => .tdn3

/-- The symbol-level states of `make_step_v2_4` (`END` is `fin`). -/
inductive Q
  | d (st : Mode) (nd : Bool)
  | pre (st : Mode) (cnt : ℕ)
  | dec (idx : ℕ) (bor pos nz : Bool)
  | term (idx : ℕ) (pos : Bool)
  | scan (k : PK) (pos nz : Bool)
  | post (k : Key)
  | fin (k : Key)
  | bad
  deriving DecidableEq

/-- **`make_step_v2_4`**, one symbol (output symbol, next state). -/
def stepQ : Q → Sym → Sym × Q
  | .d st nd, s => if kind s = .D then (s, if nd then .pre st 0 else .d st true) else (s, .bad)
  | .pre st cnt, s =>
    match kind s with
    | .bit => (s, .pre st cnt)
    | .S =>
      if 15 < cnt + 1 then (s, .bad)
      else if !s.a4 then (s, .pre st (cnt + 1))
      else match st with
        | .D => (s, .dec (cnt + 1) true false false)
        | .T => (sS false, .term (cnt + 1) false)
    | _ => (s, .bad)
  | .dec idx bor pos nz, s =>
    match kind s with
    | .bit =>
      if !pos then (s, .dec idx bor true nz)
      else
        let o := if bor then !s.a4 else s.a4
        (bitS o, .dec idx (bor && !s.a4) false (nz || o))
    | .S => if pos || s.a4 || bor then (s, .bad) else (s, .post (if nz then .contD else .contT))
    | _ => (s, .bad)
  | .term idx pos, s =>
    match kind s with
    | .bit => if pos && s.a4 then (s, .bad) else (s, .term idx (!pos))
    | .S =>
      if pos || s.a4 then (s, .bad)
      else match prog idx with
        | none => (s, .bad)
        | some k => if k.isTdn then (s, .post (exitKey k false)) else (sS true, .scan k false false)
    | _ => (s, .bad)
  | .scan k pos nz, s =>
    match kind s with
    | .bit => (s, .scan k (!pos) (nz || (pos && s.a4)))
    | .S => if pos then (s, .bad) else (s, .post (exitKey k nz))
    | _ => (s, .bad)
  | .post k, s =>
    match kind s with
    | .E => (s, .fin k)
    | .S => if s.a4 then (s, .bad) else (s, .post k)
    | .bad => (s, .bad)
    | _ => (s, .post k)
  | .fin k, s => (s, .fin k)
  | .bad, s => (s, .bad)

/-- Run the structural controller over a symbol list. -/
def runQ : Q → List Sym → List Sym × Q
  | q, [] => ([], q)
  | q, s :: l => ((stepQ q s).1 :: (runQ (stepQ q s).2 l).1, (runQ (stepQ q s).2 l).2)

/-- A counter: `(pristine b_i, working a_i)`, least significant first. -/
abbrev Ctr := List (Bool × Bool)

/-- The symbols of a counter, `(b_0 a_0)(b_1 a_1)…` (`trv.counter_syms`). -/
def ctrSyms : Ctr → List Sym
  | [] => []
  | (b, a) :: c => bitS b :: bitS a :: ctrSyms c

/-- Some working digit is `1`. -/
def anyW : Ctr → Bool
  | [] => false
  | (_, a) :: c => a || anyW c

/-- **Binary decrement with borrow**, LSB first (`dec`): the new counter and
the final borrow. -/
def decGo : Bool → Ctr → Ctr × Bool
  | bor, [] => ([], bor)
  | bor, (b, a) :: c =>
    ((b, if bor then !a else a) :: (decGo (bor && !a) c).1, (decGo (bor && !a) c).2)

/-- Unstarred counters, each preceded by its unmarked `S`. -/
def cbSyms : List Ctr → List Sym
  | [] => []
  | c :: cs => sS false :: (ctrSyms c ++ cbSyms cs)

/-- Symbols the `post` phase copies without leaving it. -/
def PostSafe (l : List Sym) : Prop :=
  ∀ s ∈ l, kind s ≠ .E ∧ kind s ≠ .bad ∧ ¬ (kind s = .S ∧ s.a4 = true)

/-- A tail the `post` phase accepts: post-safe symbols, then `E`. -/
def TailOK (tl : List Sym) : Prop := ∃ r rest, tl = r ++ eS :: rest ∧ PostSafe r

/-- **The TRAVEL word** of `trv.full_word`: `D D`, the unstarred counters
`pre`, the starred current counter `c`, the unstarred counters `post`, the
separator `S`, and the rest of the word `tl`. -/
def trvWord (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym) :
    List Sym :=
  [dS x, dS y] ++ (cbSyms pre ++ (sS true :: (ctrSyms c ++ (cbSyms post ++ sS false :: tl))))

/-- The word after a pass that erased the star and did not set another. -/
def trvWord0 (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym) :
    List Sym :=
  [dS x, dS y] ++ (cbSyms pre ++ (sS false :: (ctrSyms c ++ (cbSyms post ++ sS false :: tl))))

/-- The key a run ended with. -/
def finKey : Q → Option Key
  | .fin k => some k
  | _ => none

/-- The counter with pristine digits `pb` and working value `x`. -/
def ctrOf : List Bool → ℕ → Ctr
  | [], _ => []
  | b :: pb, x => (b, x % 2 == 1) :: ctrOf pb (x / 2)

/-- The working value of a counter that fits its width is nonzero iff some
working digit is `1`. -/
theorem anyW_ctrOf (pb : List Bool) (y : ℕ) (hy : y < 2 ^ pb.length) :
    anyW (ctrOf pb y) = decide (y ≠ 0) := by
  induction pb generalizing y with
  | nil => simp at hy; simp [ctrOf, anyW, hy]
  | cons b pb ih =>
    simp only [List.length_cons, pow_succ] at hy
    simp only [ctrOf, anyW]
    rw [ih (y / 2) (by omega)]
    by_cases h : y = 0
    · subst h; simp
    · have : y % 2 = 1 ∨ y / 2 ≠ 0 := by omega
      rcases this with h1 | h1 <;> simp [h, h1]

/-- The mode of pass `i` of a stage with counter value `v`: `D` while the
counter is nonzero. -/
def modeAt (v i : ℕ) : Mode := if i < v then .D else .T

/-- The mode a `cont` key launches (`KEYS4`: `TRVcD → D`, `TRVcT → T`). -/
def keyMode : Key → Mode
  | .contT => .T
  | _ => .D

/-- The stage entry: counter value `v` in its stage's slot. -/
structure Stage where
  x : Bool
  y : Bool
  pre : List Ctr
  pb : List Bool
  post : List Ctr
  tl : List Sym

/-- The word of a stage when its counter holds `u`. -/
def Stage.word (S : Stage) (u : ℕ) : List Sym := trvWord S.x S.y S.pre (ctrOf S.pb u) S.post S.tl

/-- The leg state before pass `i`: the mode and the carried word, obtained by
running every earlier pass and taking the mode of its key. -/
def legState (S : Stage) (v : ℕ) : ℕ → Mode × List Sym
  | 0 => (modeAt v 0, S.word v)
  | i + 1 =>
    let r := runQ (.d (legState S v i).1 false) (legState S v i).2
    (keyMode ((finKey r.2).getD .contD), r.1)

/-- The key of pass `i`. -/
def legKey (S : Stage) (v i : ℕ) : Option Key :=
  finKey (runQ (.d (legState S v i).1 false) (legState S v i).2).2

/-- The facts of a stage entry. -/
structure StageOK (S : Stage) (v : ℕ) : Prop where
  pre_lt : S.pre.length < 15
  /-- The control block has fifteen counters (`trv.NCNT`). -/
  total : S.pre.length + 1 + S.post.length = 15
  fits : v < 2 ^ S.pb.length
  tail : TailOK S.tl

/-- Run the table over bits: outputs and final state. -/
def tRun : State → List Bool → List Bool × State
  | s, [] => ([], s)
  | s, b :: l => (written s b :: (tRun (step s b) l).1, (tRun (step s b) l).2)

/-- The states `trv.build` explores: from `("D", st, 0)`, by non-failing
symbols. -/
inductive Reach : Q → Prop
  | start (μ : Mode) : Reach (.d μ false)
  | next {q : Q} (s : Sym) : Reach q → (stepQ q s).2 ≠ .bad → Reach (stepQ q s).2

/-- **The TRAVEL control codebook** (the one carried fact about the generated
table).  There is a map `φ` from the structural states to the 649 table
states such that: the header state `initial μ` reads the leading `1`, echoes
it and goes to `φ (d μ false)` (`trv.build`'s `H` states); from every reachable
state, every symbol that does not fail is read by the table bit by bit with
exactly the structural output symbol, landing on `φ` of the structural
successor (`trv.build`'s `"output mismatch"` assertion, preserved by the
minimisation); and `φ (fin k)` is a final state of live key `k`
(`key_of_final`).  This is the statement `gen_travel_trv_r5_control.py`
establishes when it emits the table. -/
def TrvCodebook : Prop :=
  ∃ φ : Q → State,
    (∀ μ : Mode, written (initial μ) true = true ∧ step (initial μ) true = φ (.d μ false)) ∧
    (∀ (q : Q) (s : Sym), Reach q → (stepQ q s).2 ≠ .bad →
      tRun (φ q) s.bits = ((stepQ q s).1.bits, φ (stepQ q s).2)) ∧
    (∀ k : Key, finalKey (φ (.fin k)) = some (.live k))

/-- Bits of a symbol list. -/
def symBits (l : List Sym) : List Bool := l.flatMap Sym.bits

/-- The key of pass `i` read in the table. -/
def tableKey (S : Stage) (v i : ℕ) : Option FinalKey :=
  finalKey (tRun (initial (legState S v i).1) (true :: symBits (legState S v i).2)).2

end Tile.Construction.Travel.RouteOK


