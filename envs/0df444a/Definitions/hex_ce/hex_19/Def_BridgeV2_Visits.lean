-- Prove2me | Definitions.hex_ce.hex_19.Def_BridgeV2_Visits
-- name    : BridgeV2_Visits
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-03T13:08:59.92927+00:00
-- url     : https://prove2.me/theorems/ce19a657-6c3c-5a12-b7ce-b4780ea44aa6
-- title:
--   Head-position bounds for bounded-cell visits
-- statement:
--   If a bidirectional-tape run visits at most $c$ tape cells and starts with its head at position $0$, then at every visited configuration $\operatorname{natAbs}(pos)+1\le c$; this transfers to the right-hand simulated head under the representation invariant.
--
--   The bound links the source machine's $O(n)$ cell-visits hypothesis to the physical output-head position needed for the output-copy phase of the bridge.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, November 24 2026, preprint, p. 5, Theorem 5.1; Lean formalization in ComparatorChallenges/NearSquareRootMultiplication.lean.

import Mathlib
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_86.hex_bd.Def_BridgeV2_Represent

/-! Bounds on head travel derived from `VisitsAtMost`.

A tape head that starts at absolute position `0` and ends at `p` while moving by
at most one cell per step must pass through every integer between `0` and `p`.
All of these positions are recorded in the `visited` finset, so `natAbs p + 1`
is at most the number of cells. -/

namespace OAI.Computability.NearSquareRoot

open IntegerMultiplication

set_option maxHeartbeats 0

/-- One `TM.advance` step shifts each head by a displacement in `{-1, 0, +1}`. -/
lemma advance_pos_shift_bounds {A Q I : Type} (m : TM.Rule A Q I)
    {x y : TM.Config A Q I} (h : TM.advance m x = some y) (i : I) :
    -1 ≤ (y.tape i).pos - (x.tape i).pos ∧
      (y.tape i).pos - (x.tape i).pos ≤ 1 := by
  unfold TM.advance at h
  cases hm : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [hm] at h
  | some o =>
      simp [hm] at h
      subst y
      rcases o with ⟨q, acts⟩
      cases hmv : (acts i).2 <;> simp [TM.Tape.apply, TM.Move.shift, hmv]

/-- Discrete intermediate value: for an upward walk, every integer between the
start and end head positions occurs at some intermediate time. -/
lemma trace_intermediate_up {A Q I : Type} (m : TM.Rule A Q I) (i : I) :
    ∀ (x : TM.Config A Q I) (u : ℕ) (c : TM.Config A Q I),
      Trace (TM.advance m) x u c →
      ∀ z : ℤ, (x.tape i).pos ≤ z → z ≤ (c.tape i).pos →
        ∃ v : ℕ, v ≤ u ∧ ∃ c' : TM.Config A Q I,
          Trace (TM.advance m) x v c' ∧ (c'.tape i).pos = z := by
  intro x u c htr
  induction htr with
  | nil x =>
      intro z hz1 hz2
      exact ⟨0, le_rfl, x, Trace.nil x, by omega⟩
  | @cons x y c n hstep htr_n ih =>
      intro z hz1 hz2
      by_cases hzy : z ≤ (y.tape i).pos
      · have hdiff := advance_pos_shift_bounds m hstep i
        have hz_eq : z = (x.tape i).pos ∨ z = (y.tape i).pos := by omega
        rcases hz_eq with rfl | rfl
        · exact ⟨0, by omega, x, Trace.nil x, rfl⟩
        · exact ⟨1, by omega, y, Trace.cons hstep (Trace.nil y), rfl⟩
      · have hyz : (y.tape i).pos ≤ z := le_of_lt (lt_of_not_ge hzy)
        obtain ⟨v, hv, c', htr_v, hc'⟩ := ih z hyz hz2
        exact ⟨1 + v, by omega, c', Trace.cons hstep htr_v, hc'⟩

/-- Discrete intermediate value: for a downward walk. -/
lemma trace_intermediate_down {A Q I : Type} (m : TM.Rule A Q I) (i : I) :
    ∀ (x : TM.Config A Q I) (u : ℕ) (c : TM.Config A Q I),
      Trace (TM.advance m) x u c →
      ∀ z : ℤ, (c.tape i).pos ≤ z → z ≤ (x.tape i).pos →
        ∃ v : ℕ, v ≤ u ∧ ∃ c' : TM.Config A Q I,
          Trace (TM.advance m) x v c' ∧ (c'.tape i).pos = z := by
  intro x u c htr
  induction htr with
  | nil x =>
      intro z hz1 hz2
      exact ⟨0, le_rfl, x, Trace.nil x, by omega⟩
  | @cons x y c n hstep htr_n ih =>
      intro z hz1 hz2
      by_cases hyz : (y.tape i).pos ≤ z
      · have hdiff := advance_pos_shift_bounds m hstep i
        have hz_eq : z = (x.tape i).pos ∨ z = (y.tape i).pos := by omega
        rcases hz_eq with rfl | rfl
        · exact ⟨0, by omega, x, Trace.nil x, rfl⟩
        · exact ⟨1, by omega, y, Trace.cons hstep (Trace.nil y), rfl⟩
      · have hzy : z ≤ (y.tape i).pos := le_of_lt (lt_of_not_ge hyz)
        obtain ⟨v, hv, c', htr_v, hc'⟩ := ih z hz1 hzy
        exact ⟨1 + v, by omega, c', Trace.cons hstep htr_v, hc'⟩

/-- Main lemma: if a run of at most `t` steps visits at most `cells` distinct
`(tape, position)` pairs and tape `i` starts at position `0`, then at any time
`u ≤ t` the head of tape `i` satisfies `natAbs pos + 1 ≤ cells`. -/
lemma VisitsAtMost_pos_bound {A Q I : Type} (m : TM.Rule A Q I)
    (init : TM.Config A Q I) (t cells : ℕ) (hvis : VisitsAtMost m init t cells)
    {u : ℕ} (hu : u ≤ t) {c : TM.Config A Q I}
    (htr : Trace (TM.advance m) init u c) (i : I)
    (hinit : (init.tape i).pos = 0) :
    Int.natAbs (c.tape i).pos + 1 ≤ cells := by
  classical
  rcases hvis with ⟨visited, hcard, hcover⟩
  let p : ℤ := (c.tape i).pos
  by_cases hp : 0 ≤ p
  · have hp_natAbs_int : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg hp
    let f : Fin (p.natAbs + 1) → {x : I × ℤ // x ∈ visited} := fun k =>
      ⟨(i, (k.1 : ℤ)), by
        have hk_le_nat : k.1 ≤ p.natAbs := Nat.le_of_lt_succ k.2
        have hk_le_int : (k.1 : ℤ) ≤ p := by
          have h : (k.1 : ℤ) ≤ (p.natAbs : ℤ) := by exact_mod_cast hk_le_nat
          omega
        obtain ⟨v, hv, c', htr_v, hc'⟩ :=
          trace_intermediate_up m i init u c htr (k.1 : ℤ)
            (by simp [hinit]) hk_le_int
        have hmem : (i, (c'.tape i).pos) ∈ visited :=
          hcover v (le_trans hv hu) c' htr_v i
        simpa [hc'] using hmem⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Fin.ext
      have hpair : (f a).1 = (f b).1 := congrArg Subtype.val hab
      have hsecond : (a.1 : ℤ) = (b.1 : ℤ) := by
        have h := congrArg (fun x : I × ℤ => x.2) hpair
        simpa [f] using h
      omega
    have hcard_le : Fintype.card (Fin (p.natAbs + 1)) ≤
        Fintype.card {x : I × ℤ // x ∈ visited} :=
      Fintype.card_le_of_injective f hf
    have hle : p.natAbs + 1 ≤ visited.card := by
      simpa [Fintype.card_coe] using hcard_le
    exact le_trans (by simpa [p] using hle) hcard
  · have hp_neg : p < 0 := lt_of_not_ge hp
    have hnp_nonneg : 0 ≤ -p := by omega
    have hnatAbs_int : (p.natAbs : ℤ) = -p := by
      rw [← Int.natAbs_neg p]
      exact Int.natAbs_of_nonneg hnp_nonneg
    let f : Fin (p.natAbs + 1) → {x : I × ℤ // x ∈ visited} := fun k =>
      ⟨(i, -((k.1 : ℤ))), by
        have hk_le_nat : k.1 ≤ p.natAbs := Nat.le_of_lt_succ k.2
        have hk_le_int : (k.1 : ℤ) ≤ -p := by
          have h : (k.1 : ℤ) ≤ (p.natAbs : ℤ) := by exact_mod_cast hk_le_nat
          omega
        have hp_le_z : p ≤ -((k.1 : ℤ)) := by omega
        obtain ⟨v, hv, c', htr_v, hc'⟩ :=
          trace_intermediate_down m i init u c htr (-((k.1 : ℤ)))
            hp_le_z (by simp [hinit])
        have hmem : (i, (c'.tape i).pos) ∈ visited :=
          hcover v (le_trans hv hu) c' htr_v i
        simpa [hc'] using hmem⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Fin.ext
      have hpair : (f a).1 = (f b).1 := congrArg Subtype.val hab
      have hsecond : -((a.1 : ℤ)) = -((b.1 : ℤ)) := by
        have h := congrArg (fun x : I × ℤ => x.2) hpair
        simpa [f] using h
      omega
    have hcard_le : Fintype.card (Fin (p.natAbs + 1)) ≤
        Fintype.card {x : I × ℤ // x ∈ visited} :=
      Fintype.card_le_of_injective f hf
    have hle : p.natAbs + 1 ≤ visited.card := by
      simpa [Fintype.card_coe] using hcard_le
    exact le_trans (by simpa [p] using hle) hcard

/-! Bridge corollaries. -/

open IntegerMultiplication.Bridge
open IntegerMultiplication.BridgeV2

/-- On the nonnegative side `headCell` is exactly `natAbs pos + 1`. -/
lemma headCell_eq_natAbs_add_one_of_headSide_false {A : Type} (T : TM.Tape A)
    (hside : headSide T = false) :
    headCell T = Int.natAbs T.pos + 1 := by
  simp [headSide] at hside
  have hpos : 0 ≤ T.pos := by omega
  have hnlt : ¬ T.pos < 0 := by omega
  have h1 : (Int.toNat T.pos : ℤ) = T.pos := Int.toNat_of_nonneg hpos
  have h2 : (Int.natAbs T.pos : ℤ) = T.pos := Int.natAbs_of_nonneg hpos
  have heq : Int.toNat T.pos = Int.natAbs T.pos := by omega
  simp [headCell, hnlt, heq]

/-- Nonnegative side: the bridge R-head is at `headCell = natAbs pos + 1 ≤ cells`. -/
lemma Represent_headR_le_cells {A Q I : Type} [Fintype A] [DecidableEq A]
    [Fintype Q] [Fintype I]
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I) (hbit : Function.Injective bit)
    (hbitsep : ∀ b, bit b ≠ sep) (hbitblank : ∀ b, bit b ≠ blank)
    (hsepblank : sep ≠ blank)
    (c : TM.Config A Q I) (side : I → Bool)
    (d : (BridgeV2.mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (hrep : BridgeV2.Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
      c side d) (cells : ℕ) (i : I)
    (hbound : Int.natAbs (c.tape i).pos + 1 ≤ cells)
    (hside : headSide (c.tape i) = false) :
    d.head (L.idxR i) ≤ cells := by
  rcases hrep with ⟨_, _, _, hheads⟩
  have hiside : side i = false := by rw [(hheads i).1, hside]
  have hhead := (hheads i).2
  simp [hiside] at hhead
  rw [hhead.1]
  rw [headCell_eq_natAbs_add_one_of_headSide_false (c.tape i) hside]
  exact hbound

/-- Negative side: the bridge R-head is parked at cell 1. -/
lemma Represent_headR_eq_one_of_headSide_true {A Q I : Type} [Fintype A]
    [DecidableEq A] [Fintype Q] [Fintype I]
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I) (hbit : Function.Injective bit)
    (hbitsep : ∀ b, bit b ≠ sep) (hbitblank : ∀ b, bit b ≠ blank)
    (hsepblank : sep ≠ blank)
    (c : TM.Config A Q I) (side : I → Bool)
    (d : (BridgeV2.mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (hrep : BridgeV2.Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
      c side d) (i : I)
    (hside : headSide (c.tape i) = true) :
    d.head (L.idxR i) = 1 := by
  rcases hrep with ⟨_, _, _, hheads⟩
  have hiside : side i = true := by rw [(hheads i).1, hside]
  have hhead := (hheads i).2
  simp [hiside] at hhead
  exact hhead.2

/-- Negative side: the parked R-head at cell 1 is within the cell budget. -/
lemma Represent_headR_le_cells_of_headSide_true {A Q I : Type} [Fintype A]
    [DecidableEq A] [Fintype Q] [Fintype I]
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I) (hbit : Function.Injective bit)
    (hbitsep : ∀ b, bit b ≠ sep) (hbitblank : ∀ b, bit b ≠ blank)
    (hsepblank : sep ≠ blank)
    (c : TM.Config A Q I) (side : I → Bool)
    (d : (BridgeV2.mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (hrep : BridgeV2.Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
      c side d) (cells : ℕ) (i : I)
    (hbound : Int.natAbs (c.tape i).pos + 1 ≤ cells)
    (hside : headSide (c.tape i) = true) :
    d.head (L.idxR i) ≤ cells := by
  rw [Represent_headR_eq_one_of_headSide_true L bit sep blank inp out start m
    hbit hbitsep hbitblank hsepblank c side d hrep i hside]
  omega

end OAI.Computability.NearSquareRoot


