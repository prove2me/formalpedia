-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.DFS_main
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:10:26.364805+00:00
-- url     : https://prove2.me/submissions/0e5f8e5b-4256-42f3-9ea6-055c385bd0d4

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_d6.hex_a5.Thm_LindbladStructLearn_Mach_B_STEP_run
import Theorems.hex_90.hex_d5.Thm_LindbladStructLearn_Mach_B_DFS_init
import Theorems.hex_a6.hex_c7.Thm_LindbladStructLearn_Gibbs_dfs_cluster_sum

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.comp_length (st : Stmt) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]
  | loop x y b ih => simp [Stmt.comp, Stmt.len, ih]
  | ite x y a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Stmt2.comp_length (st : Stmt2) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]
  | loop x y b ih => simp [Stmt2.comp, Stmt2.len, ih]
  | ite x y a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
  | iteR r a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma loop_rule2 {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      ∃ s1 m, Exec2 b (tick s) s1 m ∧ m ≤ cost ∧ Inv (j + 1) (tick s1))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) :
    ∀ s, Inv 0 s → ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ T * (cost + 2) + 1 := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ r * (cost + 2) + 1 by
    intro s hs; exact H T 0 (by ring) s hs
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨s, 1, hs, Exec2.loopDone (hend s hs), by simp⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', hT, he, hm'⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, hT, Exec2.loopStep hc hb he, ?_⟩
    nlinarith
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.mono {st : Stmt2} {s : MState} {Q Q' : MState → Prop} {c c' : ℕ} (h : Runs st s Q c)
    (hQ : ∀ s', Q s' → Q' s') (hc : c ≤ c') : Runs st s Q' c' := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm.trans hc, hQ s' hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.loop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT) (T * (cost + 2) + 1) := by
  obtain ⟨sT, m, hT, he, hm⟩ := loop_rule2 Inv T cost (fun j hj s hs => by
    obtain ⟨hc, s1, m, he, hm, hi⟩ := hstep j hj s hs
    exact ⟨hc, s1, m, he, hm, hi⟩) hend s h0
  exact ⟨tick sT, m, he, hm, sT, hT, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB.mono {X : Op (Qubits n)} {m m' : ℕ} {B B' : ℝ} (h : PB X m B) (hm : m ≤ m') (hB : B ≤ B') :
    PB X m' B' := by
  obtain ⟨c, hX, hb, hs⟩ := h
  exact ⟨c, hX, hb.trans hB, fun R hR => (hs R hR).trans hm⟩
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma comp_subset (X : Finset V) (q : V) : comp adj X q ⊆ X := Finset.filter_subset _ _
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma mem_comp_root {X : Finset V} {q : V} (hq : q ∈ X) : q ∈ comp adj X q := by
  simp only [comp, Finset.mem_filter]
  exact ⟨hq, fun Y _ hY _ => hY⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma comp_subset_of {X Y : Finset V} {q : V} (hY : Y ⊆ X) (hqY : q ∈ Y)
    (hs : Sep adj Y (X \ Y)) : comp adj X q ⊆ Y := by
  intro i hi
  simp only [comp, Finset.mem_filter] at hi
  exact hi.2 Y (Finset.mem_powerset.2 hY) hqY hs
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma comp_sep (X : Finset V) (q : V) : Sep adj (comp adj X q) (X \ comp adj X q) := by
  intro a ha b hb
  simp only [comp, Finset.mem_filter, Finset.mem_sdiff, not_and, not_forall] at ha hb
  obtain ⟨hbX, hb⟩ := hb
  obtain ⟨Y, hY, hqY, hsY, hbY⟩ := hb hbX
  exact hsY a (ha.2 Y hY hqY hsY) b (Finset.mem_sdiff.2 ⟨hbX, hbY⟩)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma comp_conn {X : Finset V} {q : V} (hq : q ∈ X) : Conn adj (comp adj X q) q := by
  refine ⟨mem_comp_root hq, fun Y hY hqY hs => ?_⟩
  refine le_antisymm hY (comp_subset_of (hY.trans (comp_subset X q)) hqY ?_)
  intro a ha b hb
  rw [Finset.mem_sdiff] at hb
  by_cases hbc : b ∈ comp adj X q
  · exact hs a ha b (Finset.mem_sdiff.2 ⟨hbc, hb.2⟩)
  · exact comp_sep X q a (hY ha) b (Finset.mem_sdiff.2 ⟨hb.1, hbc⟩)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma comp_union {C U : Finset V} {q : V} (hC : Conn adj C q) (hd : Disjoint C U)
    (hs : Sep adj C U) : comp adj (C ∪ U) q = C := by
  have h1 : comp adj (C ∪ U) q ⊆ C := by
    refine comp_subset_of Finset.subset_union_left hC.1 ?_
    intro a ha b hb
    rw [Finset.union_sdiff_left] at hb
    exact hs a ha b (Finset.mem_sdiff.1 hb).1
  refine hC.2 _ h1 (mem_comp_root (Finset.mem_union_left _ hC.1)) ?_
  intro a ha b hb
  rw [Finset.mem_sdiff] at hb
  exact comp_sep (C ∪ U) q a ha b (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hb.1, hb.2⟩)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma sub_compl_nbhd {C T U : Finset V} :
    U ⊆ T \ nbhd adj C T ↔ U ⊆ T ∧ Disjoint C U ∧ Sep adj C U := by
  constructor
  · intro h
    refine ⟨h.trans Finset.sdiff_subset, Finset.disjoint_left.2 fun a ha haU => ?_,
      fun a ha b hb hab => ?_⟩
    · have := Finset.mem_sdiff.1 (h haU)
      exact this.2 (Finset.mem_filter.2 ⟨this.1, Or.inl ha⟩)
    · have := Finset.mem_sdiff.1 (h hb)
      exact this.2 (Finset.mem_filter.2 ⟨this.1, Or.inr ⟨a, ha, hab⟩⟩)
  · rintro ⟨hU, hd, hs⟩ b hb
    refine Finset.mem_sdiff.2 ⟨hU hb, fun hn => ?_⟩
    rcases (Finset.mem_filter.1 hn).2 with h | ⟨a, ha, hab⟩
    · exact Finset.disjoint_left.1 hd h hb
    · exact hs a ha b hb hab
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma sum_decomp {M : Type*} [AddCommMonoid M] (T : Finset V) (q : V) (f : Finset V → M) :
    ∑ X ∈ T.powerset.filter (fun X => q ∈ X), f X =
      ∑ C ∈ T.powerset.filter (fun C => Conn adj C q),
        ∑ U ∈ (T \ nbhd adj C T).powerset, f (C ∪ U) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun X => comp adj X q)
    (t := T.powerset.filter (fun C => Conn adj C q))]
  · refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hC
    symm
    refine Finset.sum_nbij' (fun U => C ∪ U) (fun X => X \ C) ?_ ?_ ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_powerset, sub_compl_nbhd] at hU
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨⟨Finset.union_subset hC.1 hU.1, Finset.mem_union_left _ hC.2.1⟩,
        comp_union hC.2 hU.2.1 hU.2.2⟩
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_powerset] at hX
      obtain ⟨⟨hXT, hqX⟩, hcomp⟩ := hX
      rw [Finset.mem_powerset, sub_compl_nbhd]
      refine ⟨Finset.sdiff_subset.trans hXT, Finset.disjoint_sdiff, ?_⟩
      rw [← hcomp]; exact comp_sep X q
    · intro U hU
      rw [Finset.mem_powerset, sub_compl_nbhd] at hU
      exact Finset.union_sdiff_cancel_left hU.2.1
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_powerset] at hX
      rw [← hX.2]
      exact Finset.union_sdiff_of_subset (comp_subset X q)
    · intro U _; rfl
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_powerset] at hX ⊢
    exact ⟨(comp_subset X q).trans hX.1, comp_conn hX.2⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma card_nbhd_le (Δ : ℕ) {C T : Finset V} (hdeg : ∀ i ∈ C, ((T.filter (adj i)).erase i).card ≤ Δ) :
    (nbhd adj C T \ C).card ≤ Δ * C.card := by
  have hsub : nbhd adj C T \ C ⊆ C.biUnion (fun i => (T.filter (adj i)).erase i) := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    rcases (Finset.mem_filter.1 hj.1).2 with h | ⟨a, ha, hab⟩
    · exact absurd h hj.2
    · refine Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_erase.2 ⟨?_, ?_⟩⟩
      · rintro rfl; exact hj.2 ha
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj.1).1, hab⟩
  calc (nbhd adj C T \ C).card ≤ (C.biUnion (fun i => (T.filter (adj i)).erase i)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ C, ((T.filter (adj i)).erase i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ C, Δ := Finset.sum_le_sum hdeg
    _ = Δ * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma percolation (T : Finset V) {q : V} (hq : q ∈ T) (p : ℝ) :
    ∑ C ∈ T.powerset.filter (fun C => Conn adj C q),
      p ^ C.card * (1 - p) ^ (nbhd adj C T \ C).card = p := by
  have hall : ∀ R : Finset V, ∑ U ∈ R.powerset, p ^ U.card * (1 - p) ^ (R \ U).card = 1 := by
    intro R
    have := Finset.sum_pow_mul_eq_add_pow p (1 - p) R
    rw [show p + (1 - p) = 1 by ring, one_pow] at this
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hU)]
  have key := sum_decomp (adj := adj) T q (fun X => p ^ X.card * (1 - p) ^ (T \ X).card)
  have lhs : ∑ X ∈ T.powerset.filter (fun X => q ∈ X), p ^ X.card * (1 - p) ^ (T \ X).card = p := by
    have h1 := hall (T.erase q)
    have : ∑ X ∈ T.powerset.filter (fun X => q ∈ X), p ^ X.card * (1 - p) ^ (T \ X).card =
        ∑ U ∈ (T.erase q).powerset, p * (p ^ U.card * (1 - p) ^ ((T.erase q) \ U).card) := by
      symm
      refine Finset.sum_nbij' (fun U => insert q U) (fun X => X.erase q) ?_ ?_ ?_ ?_ ?_
      · intro U hU
        simp only [Finset.mem_powerset, Finset.mem_filter] at hU ⊢
        exact ⟨Finset.insert_subset hq (hU.trans (Finset.erase_subset _ _)), Finset.mem_insert_self _ _⟩
      · intro X hX
        simp only [Finset.mem_powerset, Finset.mem_filter] at hX ⊢
        exact Finset.erase_subset_erase _ hX.1
      · intro U hU
        simp only [Finset.mem_powerset] at hU
        exact Finset.erase_insert (fun h => by simpa using hU h)
      · intro X hX
        simp only [Finset.mem_powerset, Finset.mem_filter] at hX
        exact Finset.insert_erase hX.2
      · intro U hU
        simp only [Finset.mem_powerset] at hU
        have hqU : q ∉ U := fun h => by simpa using hU h
        rw [Finset.card_insert_of_notMem hqU, pow_succ]
        have : T \ insert q U = T.erase q \ U := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [this]; ring
    rw [this, ← Finset.mul_sum, h1, mul_one]
  rw [lhs] at key
  refine Eq.trans ?_ key.symm
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  have hrest := hall (T \ nbhd adj C T)
  refine Eq.trans (b := (p ^ C.card * (1 - p) ^ (nbhd adj C T \ C).card) *
    ∑ U ∈ (T \ nbhd adj C T).powerset, p ^ U.card * (1 - p) ^ ((T \ nbhd adj C T) \ U).card)
    (by rw [hrest, mul_one]) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [Finset.mem_powerset, sub_compl_nbhd] at hU
  rw [Finset.card_union_of_disjoint hU.2.1, pow_add]
  have hCN : C ⊆ nbhd adj C T := fun i hi => Finset.mem_filter.2 ⟨hC.1 hi, Or.inl hi⟩
  have e : (T \ (C ∪ U)).card = (nbhd adj C T \ C).card + ((T \ nbhd adj C T) \ U).card := by
    have hU' : U ⊆ T \ nbhd adj C T := sub_compl_nbhd.2 hU
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxT, hx⟩
        push Not at hx
        by_cases hxN : x ∈ nbhd adj C T
        · exact Or.inl ⟨hxN, hx.1⟩
        · exact Or.inr ⟨⟨hxT, hxN⟩, hx.2⟩
      · rintro (⟨hxN, hxC⟩ | ⟨⟨hxT, hxN⟩, hxU⟩)
        · refine ⟨(Finset.mem_filter.1 hxN).1, ?_⟩
          rintro (h | h)
          · exact hxC h
          · exact (Finset.mem_sdiff.1 (hU' h)).2 hxN
        · refine ⟨hxT, ?_⟩
          rintro (h | h)
          · exact hxN (hCN h)
          · exact hxU h
    · rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hx').1).2 (Finset.mem_sdiff.1 hx).1
  rw [e, pow_add]; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma one_sub_inv_pow_ge (Δ : ℕ) : Real.exp (-1) ≤ (1 - 1 / ((Δ : ℝ) + 1)) ^ Δ := by
  rcases Nat.eq_zero_or_pos Δ with h | h
  · subst h; simp [Real.exp_le_one_iff]
  · have hΔ : (0 : ℝ) < Δ := by exact_mod_cast h
    set u : ℝ := 1 / Δ with hu
    have hu0 : 0 < u := by positivity
    have e : 1 - 1 / ((Δ : ℝ) + 1) = 1 / (1 + u) := by rw [hu]; field_simp; ring
    have h1 : 1 + u ≤ Real.exp u := by have := Real.add_one_le_exp u; linarith
    have h2 : 1 / Real.exp u ≤ 1 / (1 + u) := one_div_le_one_div_of_le (by positivity) h1
    rw [e]
    calc Real.exp (-1) = (1 / Real.exp u) ^ Δ := by
          rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul, hu]; congr 1; field_simp
      _ ≤ (1 / (1 + u)) ^ Δ := pow_le_pow_left₀ (by positivity) h2 Δ
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m1 (k : ℕ) : (t1 k).length = PRE18a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m2 (k : ℕ) : (t2 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.zero (j : ℕ) : WordRep (ι := ι) j (fun _ => 0) := ⟨fun _ => 0, fun _ => by simp⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.add {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y + G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  exact ⟨fun w => c w + d w, fun Y => by beta_reduce; rw [hc, hd, Finset.sum_add_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.neg {j : ℕ} {F : Finset ι → ℂ} (hF : WordRep j F) : WordRep j (fun Y => -F Y) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨fun w => -c w, fun Y => by beta_reduce; rw [hc, Finset.sum_neg_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.sub {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y - G Y) := by
  have := hF.add hG.neg; simpa [sub_eq_add_neg] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.mul {i j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep i F) (hG : WordRep j G) :
    WordRep (i + j) (fun Y => F Y * G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  refine ⟨fun w => c (fun l => w (Fin.castAdd j l)) * d (fun l => w (Fin.natAdd i l)), fun Y => ?_⟩
  beta_reduce
  rw [hc, hd, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => Fin.append p.1 p.2)
    (fun w _ => ((fun l => w (Fin.castAdd j l)), (fun l => w (Fin.natAdd i l)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · rw [Fin.append_left]; exact hp.1 a
    · rw [Fin.append_right]; exact hp.2 b
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨fun l => hw _, fun l => hw _⟩
  · intro p _
    ext l <;> simp
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro p _
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
lemma conn_insert {C : Finset V} {f c : V} (hC : Conn adj C root) (hc : c ∈ C) (hcf : adj c f) :
    Conn adj (insert f C) root := by
  refine ⟨Finset.mem_insert_of_mem hC.1, fun Y hY hrY hs => ?_⟩
  have hY0 : Y ∩ C = C := by
    refine hC.2 (Y ∩ C) Finset.inter_subset_right (Finset.mem_inter.2 ⟨hrY, hC.1⟩) ?_
    intro a ha x hx
    rw [Finset.mem_sdiff, Finset.mem_inter, not_and] at hx
    refine hs a (Finset.mem_inter.1 ha).1 x ?_
    exact Finset.mem_sdiff.2 ⟨Finset.mem_insert_of_mem hx.1, fun h => hx.2 h hx.1⟩
  have hCY : C ⊆ Y := by
    intro x hx; rw [← hY0] at hx; exact (Finset.mem_inter.1 hx).1
  refine le_antisymm hY fun x hx => ?_
  rcases Finset.mem_insert.1 hx with h | h
  · subst h
    by_contra hfY
    exact hs c (hCY hc) x (Finset.mem_sdiff.2 ⟨Finset.mem_insert_self _ _, hfY⟩) hcf
  · exact hCY h
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
lemma mem_Ext_self {σ : St V} (h : Good adj T root b σ) : σ.C.toFinset ∈ Ext adj T root b σ := by
  rw [Ext, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨h.sub, h.conn, subset_rfl, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxC hxE
    have : x ∈ σ.F.toFinset ∪ σ.E.toFinset := Finset.mem_union_right _ hxE
    rw [h.bdry, Finset.mem_sdiff] at this
    exact this.2 hxC
  · rw [List.toFinset_card_of_nodup h.nodupC]; exact h.len
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
lemma Ext_leaf {σ : St V} (h : Good adj T root b σ) (hl : σ.F = [] ∨ σ.C.length = b) :
    Ext adj T root b σ = {σ.C.toFinset} := by
  ext D
  rw [Finset.mem_singleton]
  constructor
  · intro hD
    rw [Ext, Finset.mem_filter, Finset.mem_powerset] at hD
    obtain ⟨hDT, hDc, hCD, hDE, hDb⟩ := hD
    rcases hl with hF | hb
    · symm
      refine hDc.2 _ hCD h.conn.1 ?_
      intro a ha x hx hax
      rw [Finset.mem_sdiff] at hx
      have hxN : x ∈ nbhd adj σ.C.toFinset T \ σ.C.toFinset :=
        Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hDT hx.1, Or.inr ⟨a, ha, hax⟩⟩, hx.2⟩
      rw [← h.bdry, hF] at hxN
      simp only [List.toFinset_nil, Finset.empty_union] at hxN
      exact Finset.disjoint_left.1 hDE hx.1 hxN
    · symm
      refine Finset.eq_of_subset_of_card_le hCD ?_
      rw [List.toFinset_card_of_nodup h.nodupC, hb]; exact hDb
  · rintro rfl; exact mem_Ext_self h
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
lemma Ext_split {σ : St V} (h : Good adj T root b σ) {f : V} {Ft : List V} (hF : σ.F = f :: Ft)
    (L : List V) :
    Ext adj T root b σ = Ext adj T root b (incS σ f L) ∪ Ext adj T root b (excS σ f) ∧
      Disjoint (Ext adj T root b (incS σ f L)) (Ext adj T root b (excS σ f)) := by
  constructor
  · ext D
    simp only [Ext, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, incS, excS,
      List.toFinset_cons, toFinset_snoc]
    constructor
    · rintro ⟨hDT, hDc, hCD, hDE, hDb⟩
      by_cases hfD : f ∈ D
      · exact Or.inl ⟨hDT, hDc, Finset.insert_subset hfD hCD, hDE, hDb⟩
      · refine Or.inr ⟨hDT, hDc, hCD, ?_, hDb⟩
        rw [Finset.disjoint_insert_right]; exact ⟨hfD, hDE⟩
    · rintro (⟨hDT, hDc, hCD, hDE, hDb⟩ | ⟨hDT, hDc, hCD, hDE, hDb⟩)
      · exact ⟨hDT, hDc, (Finset.subset_insert _ _).trans hCD, hDE, hDb⟩
      · exact ⟨hDT, hDc, hCD, (Finset.disjoint_insert_right.1 hDE).2, hDb⟩
  · rw [Finset.disjoint_left]
    intro D h1 h2
    simp only [Ext, Finset.mem_filter, Finset.mem_powerset, incS, excS, List.toFinset_cons, toFinset_snoc] at h1 h2
    exact (Finset.disjoint_insert_right.1 h2.2.2.2.1).1 (h1.2.2.1 (Finset.mem_insert_self _ _))
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
lemma good_exc {σ : St V} (h : Good adj T root b σ) {f : V} {Ft : List V} (hF : σ.F = f :: Ft) :
    Good adj T root b (excS σ f) := by
  have hnd := h.nodupF; rw [hF] at hnd
  have hfFt : f ∉ Ft := (List.nodup_cons.1 hnd).1
  have hbd := h.bdry; have hdj := h.disj
  rw [hF] at hbd hdj
  simp only [List.toFinset_cons, toFinset_snoc] at hbd hdj
  refine ⟨h.sub, h.conn, h.nodupC, ?_, ?_, ?_, h.len⟩
  · simp only [excS, hF, List.tail_cons, List.toFinset_cons, toFinset_snoc]
    rw [← hbd]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  · simp only [excS, hF, List.tail_cons, List.toFinset_cons, toFinset_snoc]
    rw [Finset.disjoint_insert_right]
    refine ⟨by simpa using hfFt, ?_⟩
    exact Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hdj
  · simp only [excS, hF, List.tail_cons]; exact (List.nodup_cons.1 hnd).2
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
lemma good_inc {σ : St V} (h : Good adj T root b σ) {f : V} {Ft : List V} (hF : σ.F = f :: Ft)
    (hlen : σ.C.length < b) {L : List V} (hL : Adm adj T σ f L) : Good adj T root b (incS σ f L) := by
  have hnd := h.nodupF; rw [hF] at hnd
  have hfFt : f ∉ Ft := (List.nodup_cons.1 hnd).1
  have hbd := h.bdry; have hdj := h.disj
  rw [hF] at hbd hdj
  simp only [List.toFinset_cons, toFinset_snoc] at hbd hdj
  have hfB : f ∈ nbhd adj σ.C.toFinset T \ σ.C.toFinset := by
    rw [← hbd]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  rw [Finset.mem_sdiff] at hfB
  obtain ⟨hfN, hfC⟩ := hfB
  obtain ⟨hfT, hfC'⟩ := Finset.mem_filter.1 hfN
  obtain ⟨c, hc, hcf⟩ : ∃ c ∈ σ.C.toFinset, adj c f := by
    rcases hfC' with h' | h'
    · exact absurd h' hfC
    · exact h'
  have hfE : f ∉ σ.E.toFinset := fun hfE =>
    Finset.disjoint_left.1 hdj (Finset.mem_insert_self _ _) hfE
  obtain ⟨hLnd, hLs⟩ := hL
  rw [hF] at hLs
  simp only [List.toFinset_cons, toFinset_snoc] at hLs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [incS, List.toFinset_cons, toFinset_snoc]; exact Finset.insert_subset hfT h.sub
  · simp only [incS, List.toFinset_cons, toFinset_snoc]; exact conn_insert h.conn hc hcf
  · simp only [incS]
    rw [List.nodup_append]
    refine ⟨h.nodupC, List.nodup_singleton f, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb; subst hb
    intro e; subst e; exact hfC (by simpa using ha)
  · simp only [incS, hF, List.tail_cons]
    rw [toFinset_snoc, List.toFinset_append]
    ext x
    have hx1 := congrArg (x ∈ ·) hbd
    have hx2 := congrArg (x ∈ ·) hLs
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, nbhd, Finset.mem_filter,
      eq_iff_iff] at hx1 hx2 ⊢
    constructor
    · rintro ((hx | hx) | hx)
      · have := hx1.1 (Or.inl (Or.inr hx))
        refine ⟨⟨this.1.1, ?_⟩, ?_⟩
        · rcases this.1.2 with h' | ⟨i, hi, hix⟩
          · exact Or.inl (Or.inr h')
          · exact Or.inr ⟨i, Or.inr hi, hix⟩
        · rintro (rfl | h'); exact hfFt (by simpa using hx); exact this.2 h'
      · have := hx2.1 hx
        refine ⟨⟨this.1.1, Or.inr ⟨f, Or.inl rfl, this.1.2⟩⟩, ?_⟩
        rintro (rfl | h'); exact this.2 (Or.inl (Or.inr (Or.inl rfl))); exact this.2 (Or.inl (Or.inl h'))
      · have := hx1.1 (Or.inr hx)
        refine ⟨⟨this.1.1, ?_⟩, ?_⟩
        · rcases this.1.2 with h' | ⟨i, hi, hix⟩
          · exact Or.inl (Or.inr h')
          · exact Or.inr ⟨i, Or.inr hi, hix⟩
        · rintro (rfl | h'); exact hfE hx; exact this.2 h'
    · rintro ⟨⟨hxT, hxr⟩, hxn⟩
      have hxf : x ≠ f := fun e => hxn (Or.inl e)
      have hxC : x ∉ σ.C.toFinset := fun e => hxn (Or.inr e)
      rcases hxr with (e | e) | ⟨i, (rfl | hi), hix⟩
      · exact absurd e hxf
      · exact absurd e hxC
      · by_cases hFE : (x ∈ Ft) ∨ x ∈ σ.E.toFinset
        · rcases hFE with h' | h'
          · exact Or.inl (Or.inl (by simpa using h'))
          · exact Or.inr h'
        · push_neg at hFE
          refine Or.inl (Or.inr (hx2.2 ⟨⟨hxT, hix⟩, ?_⟩))
          rintro ((h' | (h' | h')) | h')
          · exact hxC h'
          · exact hxf h'
          · exact hFE.1 (by simpa using h')
          · exact hFE.2 h'
      · have := hx1.2 ⟨⟨hxT, Or.inr ⟨i, hi, hix⟩⟩, hxC⟩
        rcases this with (h' | h') | h'
        · exact absurd h' hxf
        · exact Or.inl (Or.inl (by simpa using h'))
        · exact Or.inr h'
  · simp only [incS, hF, List.tail_cons, List.toFinset_append]
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hdj, ?_⟩
    rw [hLs, Finset.disjoint_left]
    intro x hx hxE
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_union_right _ hxE)
  · simp only [incS, hF, List.tail_cons]
    refine List.Nodup.append (List.nodup_cons.1 hnd).2 hLnd ?_
    intro x hx1 hx2
    have : x ∈ L.toFinset := by simpa using hx2
    rw [hLs] at this
    exact (Finset.mem_sdiff.1 this).2 (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (by simpa using hx1))))
  · simp only [incS, List.length_append, List.length_singleton]; omega
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
theorem dfs_run (newL : St V → V → List V) (g : Finset V → ℂ)
    (hL : ∀ σ f Ft, Good adj T root b σ → σ.F = f :: Ft → σ.C.length < b → Adm adj T σ f (newL σ f)) :
    ∀ N (stack : List (St V)) (a : ℂ), (∀ σ ∈ stack, Good adj T root b σ) →
      pot adj T root b stack = N →
      (dstep b newL g)^[N] (stack, a) = ([], a + sval adj T root b g stack) := by
  intro N
  induction N with
  | zero =>
    intro stack a hg hp
    cases stack with
    | nil => simp [sval]
    | cons σ rest =>
      exfalso
      have h1 := Finset.card_pos.2 ⟨_, mem_Ext_self (hg σ (List.mem_cons_self))⟩
      simp only [pot, List.map_cons, List.sum_cons] at hp
      omega
  | succ N ih =>
    intro stack a hg hp
    cases stack with
    | nil => simp [pot] at hp
    | cons σ rest =>
      have hσ := hg σ List.mem_cons_self
      have hrest : ∀ τ ∈ rest, Good adj T root b τ := fun τ hτ => hg τ (List.mem_cons_of_mem _ hτ)
      rw [Function.iterate_succ_apply]
      by_cases hl : σ.F = [] ∨ σ.C.length = b
      · have hE := Ext_leaf hσ hl
        simp only [dstep, if_pos hl]
        rw [ih rest _ hrest]
        · simp only [sval, List.map_cons, List.sum_cons, hE, Finset.sum_singleton]; ring
        · simp only [pot, List.map_cons, List.sum_cons, hE, Finset.card_singleton] at hp
          simp only [pot]; omega
      · push_neg at hl
        obtain ⟨hF, hb⟩ := hl
        obtain ⟨f, Ft, hFe⟩ := List.exists_cons_of_ne_nil hF
        have hlt : σ.C.length < b := lt_of_le_of_ne hσ.len hb
        have hLa := hL σ f Ft hσ hFe hlt
        have hgi := good_inc hσ hFe hlt hLa
        have hge := good_exc hσ hFe
        obtain ⟨hsplit, hdisj⟩ := Ext_split hσ hFe (newL σ f)
        have hst : dstep b newL g (σ :: rest, a) =
            (incS σ f (newL σ f) :: excS σ f :: rest, a) := by
          have hnl : ¬(σ.F = [] ∨ σ.C.length = b) := by
            rintro (h | h)
            · exact hF h
            · exact hb h
          simp only [dstep, if_neg hnl]
          rw [hFe]
        rw [hst]
        have hc1 := Finset.card_pos.2 ⟨_, mem_Ext_self hgi⟩
        have hc2 := Finset.card_pos.2 ⟨_, mem_Ext_self hge⟩
        have hcard : (Ext adj T root b σ).card =
            (Ext adj T root b (incS σ f (newL σ f))).card + (Ext adj T root b (excS σ f)).card := by
          rw [hsplit, Finset.card_union_of_disjoint hdisj]
        rw [ih _ _ ?_ ?_]
        · simp only [sval, List.map_cons, List.sum_cons]
          rw [hsplit, Finset.sum_union hdisj]; ring
        · intro τ hτ
          rcases List.mem_cons.1 hτ with h | h
          · rw [h]; exact hgi
          rcases List.mem_cons.1 h with h | h
          · rw [h]; exact hge
          · exact hrest τ h
        · simp only [pot, List.map_cons, List.sum_cons] at hp ⊢
          omega
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
lemma good_st0 (hr : root ∈ T) (hb : 1 ≤ b) {L0 : List V} (hnd : L0.Nodup)
    (hL0 : L0.toFinset = (T.filter (adj root)).erase root) : Good adj T root b (st0 root L0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hnd, ?_⟩
  · simp [st0, hr]
  · simp only [st0, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    refine ⟨Finset.mem_singleton_self _, fun Y hY hrY _ => ?_⟩
    exact le_antisymm hY (Finset.singleton_subset_iff.2 hrY)
  · simp [st0]
  · simp only [st0, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_empty, hL0]
    ext x
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_sdiff, nbhd, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxT, ha⟩; exact ⟨⟨hxT, Or.inr ⟨root, rfl, ha⟩⟩, hx⟩
    · rintro ⟨⟨hxT, hx⟩, hne⟩
      rcases hx with h | ⟨i, rfl, hi⟩
      · exact absurd h hne
      · exact ⟨hne, hxT, hi⟩
  · simp [st0]
  · simp [st0]; exact hb
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
theorem card_Ext_le (Δ : ℕ) (hdeg : ∀ i ∈ T, ((T.filter (adj i)).erase i).card ≤ Δ) (L0 : List V)
    (hr : root ∈ T) :
    ((Ext adj T root b (st0 root L0)).card : ℝ) ≤ (Real.exp 1 * ((Δ : ℝ) + 1)) ^ b := by
  set p : ℝ := 1 / ((Δ : ℝ) + 1) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one (by positivity)]; linarith
  have hq := one_sub_inv_pow_ge Δ
  have hq0 : 0 ≤ 1 - p := by linarith
  have hperc := percolation (adj := adj) T hr p
  have hsub : Ext adj T root b (st0 root L0) ⊆ T.powerset.filter (fun C => Conn adj C root) := by
    intro D hD
    simp only [Ext, Finset.mem_filter] at hD ⊢
    exact ⟨hD.1, hD.2.1⟩
  set c : ℝ := (p * Real.exp (-1)) ^ b with hc
  have hc0 : 0 < c := by positivity
  have hterm : ∀ D ∈ Ext adj T root b (st0 root L0), c ≤ p ^ D.card * (1 - p) ^ (nbhd adj D T \ D).card := by
    intro D hD
    simp only [Ext, Finset.mem_filter, Finset.mem_powerset] at hD
    have hDb := hD.2.2.2.2
    have hdegD : ∀ i ∈ D, ((T.filter (adj i)).erase i).card ≤ Δ := fun i hi => hdeg i (hD.1 hi)
    have hbd := card_nbhd_le (adj := adj) Δ hdegD
    have hq' : Real.exp (-1) ≤ (1 - p) ^ Δ := by rw [hp]; exact hq
    have h1 : p ^ b ≤ p ^ D.card := pow_le_pow_of_le_one hp0.le hp1 hDb
    have h2 : Real.exp (-1) ^ b ≤ Real.exp (-1) ^ D.card :=
      pow_le_pow_of_le_one (Real.exp_pos _).le (by rw [Real.exp_le_one_iff]; norm_num) hDb
    have h3 : Real.exp (-1) ^ D.card ≤ ((1 - p) ^ Δ) ^ D.card := pow_le_pow_left₀ (Real.exp_pos _).le hq' _
    have h4 : (1 - p) ^ (Δ * D.card) ≤ (1 - p) ^ (nbhd adj D T \ D).card :=
      pow_le_pow_of_le_one hq0 (by linarith) hbd
    calc c = p ^ b * Real.exp (-1) ^ b := by rw [hc, mul_pow]
      _ ≤ p ^ D.card * ((1 - p) ^ Δ) ^ D.card :=
          mul_le_mul h1 (h2.trans h3) (by positivity) (by positivity)
      _ = p ^ D.card * (1 - p) ^ (Δ * D.card) := by rw [pow_mul]
      _ ≤ p ^ D.card * (1 - p) ^ (nbhd adj D T \ D).card :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have h1 : ((Ext adj T root b (st0 root L0)).card : ℝ) * c ≤ p := by
    rw [← hperc]
    have hsc : ((Ext adj T root b (st0 root L0)).card : ℝ) * c = ∑ _D ∈ Ext adj T root b (st0 root L0), c := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsc]
    calc ∑ _D ∈ Ext adj T root b (st0 root L0), c
        ≤ ∑ D ∈ Ext adj T root b (st0 root L0), p ^ D.card * (1 - p) ^ (nbhd adj D T \ D).card :=
          Finset.sum_le_sum hterm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : ((Ext adj T root b (st0 root L0)).card : ℝ) ≤ 1 / c := by
    rw [le_div_iff₀ hc0]; linarith
  calc _ ≤ 1 / c := h2
    _ = (Real.exp 1 * ((Δ : ℝ) + 1)) ^ b := by
        rw [hc, hp, mul_pow, Real.exp_neg, one_div, one_div, inv_pow, mul_pow, inv_pow]
        rw [mul_inv, inv_inv, inv_inv, mul_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable (C F E : List ℤ)
lemma foldl_gIns (L acc : List ℤ) (hacc : acc.Nodup) :
    (L.foldl (gIns C F E) acc).Nodup ∧
      ∀ x, x ∈ L.foldl (gIns C F E) acc ↔ x ∈ acc ∨ (x ∈ L ∧ ¬(x ∈ C ∨ x ∈ F ∨ x ∈ E)) := by
  induction L generalizing acc with
  | nil => simp [hacc]
  | cons a L ih =>
    simp only [List.foldl_cons]
    have h1 : (gIns C F E acc a).Nodup ∧
        ∀ x, x ∈ gIns C F E acc a ↔ x ∈ acc ∨ (x = a ∧ ¬(x ∈ C ∨ x ∈ F ∨ x ∈ E)) := by
      unfold gIns
      split_ifs with h
      · refine ⟨hacc, fun x => ⟨fun hx => Or.inl hx, ?_⟩⟩
        rintro (hx | ⟨rfl, hx⟩)
        · exact hx
        · rcases h with h | h | h | h
          · exact absurd (Or.inl h) hx
          · exact absurd (Or.inr (Or.inl h)) hx
          · exact absurd (Or.inr (Or.inr h)) hx
          · exact h
      · push_neg at h
        refine ⟨List.nodup_append.2 ⟨hacc, List.nodup_singleton a, ?_⟩, fun x => ?_⟩
        · intro x hx y hy; rw [List.mem_singleton] at hy; rintro rfl; exact h.2.2.2 (hy ▸ hx)
        · simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro (hx | rfl)
            · exact Or.inl hx
            · exact Or.inr ⟨rfl, by tauto⟩
          · rintro (hx | ⟨rfl, -⟩)
            · exact Or.inl hx
            · exact Or.inr rfl
    obtain ⟨i1, i2⟩ := ih _ h1.1
    refine ⟨i1, fun x => ?_⟩
    rw [i2, h1.2]
    simp only [List.mem_cons]
    tauto
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable (C F E : List ℤ)
lemma foldl_gIns2 (im : ℤ → ℤ) (SC SB : ℤ) (sites acc : List ℤ) (hacc : acc.Nodup) :
    (sites.foldl (fun acc s => (Mach.B.siteEnt im SC SB s).foldl (gIns C F E) acc) acc).Nodup ∧
      ∀ x, x ∈ sites.foldl (fun acc s => (Mach.B.siteEnt im SC SB s).foldl (gIns C F E) acc) acc ↔
        x ∈ acc ∨ ((∃ s ∈ sites, x ∈ Mach.B.siteEnt im SC SB s) ∧ ¬(x ∈ C ∨ x ∈ F ∨ x ∈ E)) := by
  induction sites generalizing acc with
  | nil => simp [hacc]
  | cons a L ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_gIns C F E (Mach.B.siteEnt im SC SB a) acc hacc
    obtain ⟨i1, i2⟩ := ih _ h1
    refine ⟨i1, fun x => ?_⟩
    rw [i2, h2]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma newLm_eq (im : ℤ → ℤ) (rA SC SB : ℤ) (C F E : List ℤ) (f : ℤ) :
    Mach.B.newLm im rA SC SB C F E f =
      (Mach.B.sitesL im (Mach.B.recOf rA f)).foldl
        (fun acc s => (Mach.B.siteEnt im SC SB s).foldl (gIns C F E) acc) [] := rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
theorem newLm_adm {n : ℕ} (im : ℤ → ℤ) (rA SC SB : ℤ) (S : List ℤ) (hS0 : ∀ q ∈ S, 0 < q)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ Mach.B.sitesL im q, 0 ≤ x ∧ x < n)
    (hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ Mach.B.siteEnt im SC SB x ↔ t ∈ S ∧ x ∈ Mach.B.sitesL im t)
    (σ : St ℤ) (h0 : (0 : ℤ) ∈ σ.C) (f : ℤ) (hf : f ∈ insert 0 S.toFinset) :
    Adm (adjZ im rA) (insert 0 S.toFinset) σ f (Mach.B.newLm im rA SC SB σ.C σ.F σ.E f) := by
  obtain ⟨hnd, hmem⟩ := foldl_gIns2 σ.C σ.F σ.E im SC SB (Mach.B.sitesL im (Mach.B.recOf rA f)) [] List.nodup_nil
  rw [← newLm_eq] at hnd hmem
  have hrec : Mach.B.recOf rA f ∈ rA :: S := by
    unfold Mach.B.recOf
    split_ifs with h
    · exact List.mem_cons_self
    · rcases Finset.mem_insert.1 hf with h' | h'
      · exact absurd h' h
      · exact List.mem_cons_of_mem _ (List.mem_toFinset.1 h')
  refine ⟨hnd, ?_⟩
  ext x
  rw [List.mem_toFinset, hmem]
  simp only [List.not_mem_nil, false_or, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨⟨s, hs, hx⟩, hn⟩
    obtain ⟨hs0, hsn⟩ := hsite _ hrec s hs
    obtain ⟨hxS, hsx⟩ := (hidx s hs0 hsn x).1 hx
    have hx0 : x ≠ 0 := (hS0 x hxS).ne'
    refine ⟨⟨Or.inr hxS, s, hs, ?_⟩, by tauto⟩
    unfold Mach.B.recOf; rw [if_neg hx0]; exact hsx
  · rintro ⟨⟨hxT, s, hs, hsx⟩, hn⟩
    have hxS : x ∈ S := by
      rcases hxT with rfl | h
      · exact absurd (Or.inl (Or.inl h0)) hn
      · exact h
    have hx0 : x ≠ 0 := (hS0 x hxS).ne'
    unfold Mach.B.recOf at hsx; rw [if_neg hx0] at hsx
    obtain ⟨hs0, hsn⟩ := hsite _ hrec s hs
    exact ⟨⟨s, hs, (hidx s hs0 hsn x).2 ⟨hxS, hsx⟩⟩, by tauto⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
theorem L0_spec {n : ℕ} (im : ℤ → ℤ) (rA SC SB : ℤ) (S : List ℤ) (hS0 : ∀ q ∈ S, 0 < q)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ Mach.B.sitesL im q, 0 ≤ x ∧ x < n)
    (hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ Mach.B.siteEnt im SC SB x ↔ t ∈ S ∧ x ∈ Mach.B.sitesL im t) :
    (Mach.B.newLm im rA SC SB [0] [] [] 0).Nodup ∧
      (Mach.B.newLm im rA SC SB [0] [] [] 0).toFinset =
        ((insert 0 S.toFinset).filter (adjZ im rA 0)).erase 0 := by
  have h := newLm_adm (n := n) im rA SC SB S hS0 hsite hidx ⟨[0], [], []⟩ (by simp) 0 (Finset.mem_insert_self _ _)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  ext x; simp [and_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {T : Finset V} {root : V} {b : ℕ}
lemma dstep_leaf (newL : St V → V → List V) (g : Finset V → ℂ) (σ : St V) (rest : List (St V)) (a : ℂ)
    (hl : σ.F = [] ∨ σ.C.length = b) : dstep b newL g (σ :: rest, a) = (rest, a + g σ.C.toFinset) := by
  simp only [dstep, if_pos hl]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {T : Finset V} {root : V} {b : ℕ}
lemma dstep_split (newL : St V → V → List V) (g : Finset V → ℂ) (σ : St V) (rest : List (St V)) (a : ℂ)
    (f : V) (Ft : List V) (hF : σ.F = f :: Ft) (hb : σ.C.length ≠ b) :
    dstep b newL g (σ :: rest, a) = (incS σ f (newL σ f) :: excS σ f :: rest, a) := by
  have hnl : ¬(σ.F = [] ∨ σ.C.length = b) := by
    rintro (h | h)
    · rw [hF] at h; exact List.cons_ne_nil _ _ h
    · exact hb h
  simp only [dstep, if_neg hnl]
  rw [hF]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {T : Finset V} {root : V} {b : ℕ}
lemma pot_nil : pot adj T root b [] = 0 := by simp [pot]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {T : Finset V} {root : V} {b : ℕ}
lemma dstep_one (newL : St V → V → List V) (g : Finset V → ℂ) (Pr : St V → Prop)
    (hL : ∀ σ f Ft, Good adj T root b σ → Pr σ → σ.F = f :: Ft → σ.C.length < b →
      Adm adj T σ f (newL σ f))
    (hPi : ∀ σ f Ft, Good adj T root b σ → Pr σ → σ.F = f :: Ft → σ.C.length < b → Pr (incS σ f (newL σ f)))
    (hPe : ∀ σ f Ft, Good adj T root b σ → Pr σ → σ.F = f :: Ft → Pr (excS σ f))
    (stack : List (St V)) (a : ℂ) (hg : ∀ σ ∈ stack, Good adj T root b σ ∧ Pr σ) (hne : stack ≠ []) :
    (∀ σ ∈ (dstep b newL g (stack, a)).1, Good adj T root b σ ∧ Pr σ) ∧
      pot adj T root b (dstep b newL g (stack, a)).1 + 1 = pot adj T root b stack := by
  obtain ⟨σ, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hσ := hg σ List.mem_cons_self
  have hrest : ∀ τ ∈ rest, Good adj T root b τ ∧ Pr τ := fun τ hτ => hg τ (List.mem_cons_of_mem _ hτ)
  by_cases hl : σ.F = [] ∨ σ.C.length = b
  · rw [dstep_leaf newL g σ rest a hl]
    refine ⟨hrest, ?_⟩
    have hE := Ext_leaf hσ.1 hl
    simp only [pot, List.map_cons, List.sum_cons, hE, Finset.card_singleton]; omega
  · push_neg at hl
    obtain ⟨hF, hb⟩ := hl
    obtain ⟨f, Ft, hFe⟩ := List.exists_cons_of_ne_nil hF
    have hlt : σ.C.length < b := lt_of_le_of_ne hσ.1.len hb
    have hLa := hL σ f Ft hσ.1 hσ.2 hFe hlt
    have hgi := good_inc hσ.1 hFe hlt hLa
    have hge := good_exc hσ.1 hFe
    obtain ⟨hsplit, hdisj⟩ := Ext_split hσ.1 hFe (newL σ f)
    rw [dstep_split newL g σ rest a f Ft hFe hb]
    have hc1 := Finset.card_pos.2 ⟨_, mem_Ext_self hgi⟩
    have hc2 := Finset.card_pos.2 ⟨_, mem_Ext_self hge⟩
    have hcard : (Ext adj T root b σ).card =
        (Ext adj T root b (incS σ f (newL σ f))).card + (Ext adj T root b (excS σ f)).card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    refine ⟨fun τ hτ => ?_, ?_⟩
    · rcases List.mem_cons.1 hτ with h | h
      · rw [h]; exact ⟨hgi, hPi σ f Ft hσ.1 hσ.2 hFe hlt⟩
      rcases List.mem_cons.1 h with h | h
      · rw [h]; exact ⟨hge, hPe σ f Ft hσ.1 hσ.2 hFe⟩
      · exact hrest τ h
    · simp only [pot, List.map_cons, List.sum_cons]
      omega
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {T : Finset V} {root : V} {b : ℕ}
lemma dstep_iter (newL : St V → V → List V) (g : Finset V → ℂ) (Pr : St V → Prop)
    (hL : ∀ σ f Ft, Good adj T root b σ → Pr σ → σ.F = f :: Ft → σ.C.length < b →
      Adm adj T σ f (newL σ f))
    (hPi : ∀ σ f Ft, Good adj T root b σ → Pr σ → σ.F = f :: Ft → σ.C.length < b → Pr (incS σ f (newL σ f)))
    (hPe : ∀ σ f Ft, Good adj T root b σ → Pr σ → σ.F = f :: Ft → Pr (excS σ f))
    (stack : List (St V)) (a : ℂ) (hg : ∀ σ ∈ stack, Good adj T root b σ ∧ Pr σ) (N : ℕ)
    (hN : pot adj T root b stack = N) :
    ∀ j ≤ N, (∀ σ ∈ ((dstep b newL g)^[j] (stack, a)).1, Good adj T root b σ ∧ Pr σ) ∧
      pot adj T root b ((dstep b newL g)^[j] (stack, a)).1 = N - j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨hg, by simp [hN]⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hne : ((dstep b newL g)^[j] (stack, a)).1 ≠ [] := by
      intro h; rw [h, pot_nil] at h2; omega
    obtain ⟨g1, g2⟩ := dstep_one newL g Pr hL hPi hPe _ ((dstep b newL g)^[j] (stack, a)).2 h1 hne
    rw [Function.iterate_succ_apply']
    have e : ((dstep b newL g)^[j] (stack, a)) =
        (((dstep b newL g)^[j] (stack, a)).1, ((dstep b newL g)^[j] (stack, a)).2) := rfl
    rw [e]
    exact ⟨g1, by omega⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Runs.sq_append {Q R : MState → Prop} {c1 c2 : ℕ} :
    ∀ (l1 l2 : List Stmt2) (s : MState), l1 ≠ [] → l2 ≠ [] → Runs (sq l1) s R c1 →
      (∀ s', R s' → Runs (sq l2) s' Q c2) → Runs (sq (l1 ++ l2)) s Q (c1 + c2) := by
  intro l1
  induction l1 generalizing c1 with
  | nil => intro _ _ h; exact absurd rfl h
  | cons a t ih =>
    intro l2 s _ h2 ha hb
    cases t with
    | nil =>
      obtain ⟨b, l2', rfl⟩ := List.exists_cons_of_ne_nil h2
      exact Runs.seq ha hb
    | cons b t' =>
      obtain ⟨s', m, he, hm, hR⟩ := ha
      cases he with
      | seq he1 he2 =>
        rename_i s1 m1 m2
        obtain ⟨s'', m', he', hm', hQ⟩ := ih (c1 := m2) l2 s1 (List.cons_ne_nil _ _) h2 ⟨s', m2, he2, le_rfl, hR⟩ hb
        exact ⟨s'', m1 + m', Exec2.seq he1 he', by omega, hQ⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma recOf_mem (rA : ℤ) (S : List ℤ) (f : ℤ) (hf : f ∈ insert (0 : ℤ) S.toFinset) : recOf rA f ∈ rA :: S := by
  unfold recOf
  split_ifs with h
  · exact List.mem_cons_self
  · rcases Finset.mem_insert.1 hf with h' | h'
    · exact absurd h' h
    · exact List.mem_cons_of_mem _ (List.mem_toFinset.1 h')
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma sitesL_length (im : ℤ → ℤ) (q : ℤ) : (sitesL im q).length = (im q).toNat := by
  simp [sitesL]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma siteEnt_length (im : ℤ → ℤ) (SC SB x : ℤ) : (siteEnt im SC SB x).length = (im (SC + x)).toNat := by
  simp [siteEnt]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma deg_adjZ {n : ℕ} (im : ℤ → ℤ) (k d : ℕ) (rA SC SB : ℤ) (S : List ℤ) (hS0 : ∀ q ∈ S, 0 < q)
    (hrecK : ∀ q ∈ rA :: S, 0 ≤ im q ∧ im q ≤ k)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ sitesL im q, 0 ≤ x ∧ x < n)
    (hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ siteEnt im SC SB x ↔ t ∈ S ∧ x ∈ sitesL im t)
    (hcnt : ∀ x : ℤ, 0 ≤ x → x < n → 0 ≤ im (SC + x) ∧ im (SC + x) ≤ d) :
    ∀ i ∈ insert (0 : ℤ) S.toFinset,
      (((insert (0 : ℤ) S.toFinset).filter (adjZ im rA i)).erase i).card ≤ k * d + 1 := by
  intro i hi
  have hri := recOf_mem rA S i hi
  set Ls := (sitesL im (recOf rA i)).flatMap (siteEnt im SC SB) with hLs
  have hsub : (((insert (0 : ℤ) S.toFinset).filter (adjZ im rA i)).erase i) ⊆ insert 0 Ls.toFinset := by
    intro j hj
    obtain ⟨_, hj⟩ := Finset.mem_erase.1 hj
    obtain ⟨hjT, s, hs1, hs2⟩ := Finset.mem_filter.1 hj
    rcases Finset.mem_insert.1 hjT with rfl | hjS
    · exact Finset.mem_insert_self _ _
    · have hjS' := List.mem_toFinset.1 hjS
      have hj0 : j ≠ 0 := (hS0 j hjS').ne'
      rw [recOf, if_neg hj0] at hs2
      obtain ⟨h0, hn⟩ := hsite _ hri s hs1
      exact Finset.mem_insert_of_mem
        (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨s, hs1, (hidx s h0 hn j).2 ⟨hjS', hs2⟩⟩))
  have hlen : Ls.length ≤ k * d := by
    rw [hLs, List.length_flatMap]
    have h1 : ∀ x ∈ (sitesL im (recOf rA i)).map (fun x => (siteEnt im SC SB x).length), x ≤ d := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h0, hn⟩ := hsite _ hri s hs
      rw [siteEnt_length]
      have := hcnt s h0 hn
      omega
    have h2 := List.sum_le_card_nsmul _ d h1
    rw [List.length_map, sitesL_length, smul_eq_mul] at h2
    have h3 : (im (recOf rA i)).toNat ≤ k := by have := hrecK _ hri; omega
    calc _ ≤ (im (recOf rA i)).toNat * d := h2
      _ ≤ k * d := Nat.mul_le_mul_right _ h3
  calc _ ≤ (insert 0 Ls.toFinset).card := Finset.card_le_card hsub
    _ ≤ Ls.toFinset.card + 1 := Finset.card_insert_le _ _
    _ ≤ Ls.length + 1 := by have := List.toFinset_card_le Ls; omega
    _ ≤ k * d + 1 := by omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma pot_st0_le {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {T : Finset V} {r : V}
    {m Δ : ℕ} (hdeg : ∀ i ∈ T, ((T.filter (adj i)).erase i).card ≤ Δ) (hr : r ∈ T) (L0 : List V) :
    pot adj T r m [st0 r L0] ≤ 2 * (3 * (Δ + 1)) ^ m := by
  have h := LindbladStructLearn.Gibbs.card_Ext_le (adj := adj) (T := T) (root := r) (b := m) Δ hdeg L0 hr
  have he : Real.exp 1 * ((Δ : ℝ) + 1) ≤ 3 * ((Δ : ℝ) + 1) := by
    have := Real.exp_one_lt_d9
    have : (0 : ℝ) ≤ Δ := by positivity
    nlinarith
  have h2 : ((Ext adj T r m (st0 r L0)).card : ℝ) ≤ ((3 * (Δ + 1) : ℕ) : ℝ) ^ m := by
    refine h.trans ?_
    push_cast
    exact pow_le_pow_left₀ (by positivity) he m
  have h3 : (Ext adj T r m (st0 r L0)).card ≤ (3 * (Δ + 1)) ^ m := by exact_mod_cast h2
  simp only [LindbladStructLearn.Gibbs.pot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma LEAFp_rng : ∀ q ∈ LEAFp, 500 ≤ q ∧ q < 700 := by
  intro q hq
  simp only [LEAFp, UNIp, LTBp, BTp, REGp, CSp, TGSGp, RBp, TTp, CFp, MOBp, TMPtrs, mainPtrs, qPtrs,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma NEWLp_rng : ∀ q ∈ NEWLp, 716 ≤ q ∧ q ≤ 735 := by
  intro q hq
  simp only [NEWLp, Finset.mem_insert, Finset.mem_singleton] at hq
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma DFSp_rng : ∀ q ∈ DFSp, (500 ≤ q ∧ q < 700) ∨ (709 ≤ q ∧ q ≤ 749) := by
  intro q hq
  simp only [DFSp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with (h | h) | h
  · exact Or.inl (LEAFp_rng q h)
  · have := NEWLp_rng q h; omega
  · omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma notDFSp {q : ℕ} (h : q < 500 ∨ (700 ≤ q ∧ q < 709)) : q ∉ DFSp := fun hq => by
  have := DFSp_rng q hq; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
variable {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
lemma DH.recK (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) :
    ∀ q ∈ rA :: S, 0 ≤ s0.intMem q ∧ s0.intMem q ≤ k := fun q hq => by
  obtain ⟨⟨h1, h2, -, -⟩, -⟩ := H.hrec q hq; exact ⟨h1, h2⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
variable {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
lemma DH.deg (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) :
    ∀ i ∈ insert (0 : ℤ) S.toFinset,
      (((insert (0 : ℤ) S.toFinset).filter (adjZ s0.intMem rA i)).erase i).card ≤ k * d + 1 :=
  deg_adjZ (n := n) s0.intMem k d rA SC SB S H.hS0 H.recK H.hsite H.hidx H.hcnt
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
theorem DFS_main {s : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
    (H : DH s n k d m rA SC SB LCb NLb W STK β S) :
    Runs DFS s (fun u => u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ DFSp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ DFSr → u.core.regs q = s.core.regs q) ∧
      (∀ a, a < LCb → u.intMem a = s.intMem a) ∧ (∀ a, a < W → u.core.mem a = s.core.mem a) ∧
      cpx (u.core.regs 700) (u.core.regs 701) =
        Tm (recP (n := n) s.intMem k rA) (recP s.intMem k) (zF s.core.mem k β) m S.toFinset)
      (NEWLc k d m + 14 * frameS k d m + 100 + (2 * (3 * (k * d + 2)) ^ m * (STEPb k d m + 2) + 1)) := by
  have hm1 := H.hm
  set L0 := newLm s.intMem rA SC SB [0] [] [] 0 with hL0
  set nL := nLf s.intMem rA SC SB with hnL
  set g := gF n s.intMem s.core.mem k β rA m with hg
  set adj := adjZ s.intMem rA with hadj
  set T := insert (0 : ℤ) S.toFinset with hT
  obtain ⟨hnd, hfs⟩ := LindbladStructLearn.Gibbs.L0_spec (n := n) s.intMem rA SC SB S H.hS0 H.hsite H.hidx
  have hr : (0 : ℤ) ∈ T := Finset.mem_insert_self _ _
  have hst0 : Good adj T 0 m (st0 0 L0) := LindbladStructLearn.Gibbs.good_st0 hr hm1 hnd hfs
  have hPr0 : PrS (st0 (0 : ℤ) L0) := ⟨⟨[], rfl⟩, List.nodup_nil⟩
  have hL : ∀ σ f Ft, Good adj T 0 m σ → σ.F = f :: Ft → σ.C.length < m → Adm adj T σ f (nL σ f) := by
    intro σ f Ft hgσ hF _
    have h0 : (0 : ℤ) ∈ σ.C := List.mem_toFinset.1 hgσ.conn.1
    have hfT : f ∈ T := by
      have h1 : f ∈ σ.F.toFinset ∪ σ.E.toFinset :=
        Finset.mem_union_left _ (List.mem_toFinset.2 (by rw [hF]; exact List.mem_cons_self))
      rw [hgσ.bdry] at h1
      exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 h1).1).1
    exact LindbladStructLearn.Gibbs.newLm_adm (n := n) s.intMem rA SC SB S H.hS0 H.hsite H.hidx σ h0 f hfT
  have hPi : ∀ σ f Ft, Good adj T 0 m σ → PrS σ → σ.F = f :: Ft → σ.C.length < m → PrS (incS σ f (nL σ f)) := by
    intro σ f Ft _ hP _ _
    obtain ⟨⟨Ct, hC⟩, hE⟩ := hP
    exact ⟨⟨Ct ++ [f], by simp [incS, hC]⟩, hE⟩
  have hPe : ∀ σ f Ft, Good adj T 0 m σ → PrS σ → σ.F = f :: Ft → PrS (excS σ f) := by
    intro σ f Ft hgσ hP hF
    obtain ⟨⟨Ct, hC⟩, hE⟩ := hP
    refine ⟨⟨Ct, hC⟩, ?_⟩
    simp only [excS]
    refine List.nodup_append.2 ⟨hE, List.nodup_singleton _, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hb; subst hab
    have h1 : a ∈ σ.F.toFinset := List.mem_toFinset.2 (by rw [hF]; exact List.mem_cons_self)
    exact Finset.disjoint_left.1 hgσ.disj h1 (List.mem_toFinset.2 ha)
  set N := pot adj T 0 m [st0 0 L0] with hN
  have hiter := LindbladStructLearn.Gibbs.dstep_iter (adj := adj) (T := T) (root := 0) (b := m) nL g PrS
    (fun σ f Ft h1 _ h3 h4 => hL σ f Ft h1 h3 h4) hPi hPe [st0 0 L0] 0
    (fun τ hτ => by rw [List.mem_singleton.1 hτ]; exact ⟨hst0, hPr0⟩) N hN.symm
  have hfin := LindbladStructLearn.Gibbs.dfs_run (adj := adj) (T := T) (root := 0) (b := m) nL g hL N
    [st0 0 L0] 0 (fun τ hτ => by rw [List.mem_singleton.1 hτ]; exact hst0) hN.symm
  have hNle : N ≤ 2 * (3 * (k * d + 2)) ^ m := by
    have := pot_st0_le (adj := adj) (T := T) (r := 0) (m := m) H.deg hr L0
    rwa [show k * d + 1 + 1 = k * d + 2 by ring] at this
  have hlist : DFS = sq ((IN1 ++ ([NEWL] ++ (IN2 ++ ([GCP 716] ++ IN3)))) ++ [.loop 709 10 STEP]) := rfl
  rw [hlist]
  set it : ℕ → List (St ℤ) × ℂ := fun j => (LindbladStructLearn.Gibbs.dstep m nL g)^[j] ([st0 0 L0], 0)
    with hit
  refine Runs.mono (c := (NEWLc k d m + 14 * frameS k d m + 100) + (N * (STEPb k d m + 2) + 1)) ?_ (fun _ h => h)
    (by have := Nat.mul_le_mul_right (STEPb k d m + 2) hNle; omega)
  refine Runs.sq_append _ [.loop 709 10 STEP] s (by simp [IN1]) (by simp) (DFS_init H) (fun z hz => ?_)
  have hloop := Runs.loop (x := 709) (y := 10) (b := STEP)
    (fun j u => MInv s k d m LCb W STK (it j).1 (it j).2 u) N (STEPb k d m) ?_ ?_ z hz
  · refine hloop.mono (fun u hu => ?_) le_rfl
    obtain ⟨sT, hsT, rfl⟩ := hu
    have hitN : it N = ([], 0 + sval adj T 0 m g [st0 0 L0]) := hfin
    simp only [hitN] at hsT
    obtain ⟨uo, ud, up, ur, ui, um, -, -, -, uacc⟩ := hsT
    refine ⟨uo, ud, up, ur, ui, um, ?_⟩
    show cpx (sT.core.regs 700) (sT.core.regs 701) = _
    rw [uacc]
    simp only [sval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, hg, gF]
    exact LindbladStructLearn.Gibbs.dfs_cluster_sum (n := n) s.intMem k m hm1 rA S H.hS0 H.hsite H.hlet
      (zF s.core.mem k β) L0
  · intro j hj u hu
    obtain ⟨hgj, hpj⟩ := hiter j hj.le
    have hne : (it j).1 ≠ [] := by
      intro he
      have : pot adj T 0 m (it j).1 = 0 := by rw [he]; exact LindbladStructLearn.Gibbs.pot_nil
      simp only [hit] at this
      omega
    obtain ⟨σ, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
    have u10 : u.core.ptrs 10 = 0 := by rw [hu.2.2.1 10 (notDFSp (by omega)), H.h10]
    refine ⟨by rw [hu.2.2.2.2.2.2.1, u10, hcons]; simp, ?_⟩
    have key : it (j + 1) = LindbladStructLearn.Gibbs.dstep m nL g (σ :: rest, (it j).2) := by
      simp only [hit]
      rw [Function.iterate_succ_apply']
      congr 1
      exact Prod.ext hcons rfl
    have hu' : MInv s k d m LCb W STK (σ :: rest) (it j).2 (tick u) := by rw [← hcons]; exact hu
    have hgs : ∀ τ ∈ σ :: rest, Good adj T 0 m τ ∧ PrS τ := by rw [← hcons]; exact hgj
    have hgn : ∀ τ ∈ (LindbladStructLearn.Gibbs.dstep m nL g (σ :: rest, (it j).2)).1,
        Good adj T 0 m τ ∧ PrS τ := by rw [← key]; exact (hiter (j + 1) hj).1
    have hS := STEP_run H σ rest (it j).2 (tick u) hu' hgs hgn
    show Runs STEP (tick u) (fun s1 => MInv s k d m LCb W STK (it (j + 1)).1 (it (j + 1)).2 (tick s1)) _
    rw [key]
    exact hS.mono (fun x hx => hx) le_rfl
  · intro u hu
    have hitN : it N = ([], 0 + sval adj T 0 m g [st0 0 L0]) := hfin
    rw [hitN] at hu
    rw [hu.2.2.2.2.2.2.1, hu.2.2.1 10 (notDFSp (by omega)), H.h10]
    simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_mem18 (s : MState) (a : ℕ) : (setpc s a).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_intMem18 (s : MState) (a : ℕ) : (setpc s a).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_durations18 (s : MState) (a : ℕ) : (setpc s a).durations = s.durations := rfl
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
theorem _root_.solution :
    ∀ {s : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
    (H : DH s n k d m rA SC SB LCb NLb W STK β S),
    Runs DFS s (fun u => u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ DFSp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ DFSr → u.core.regs q = s.core.regs q) ∧
      (∀ a, a < LCb → u.intMem a = s.intMem a) ∧ (∀ a, a < W → u.core.mem a = s.core.mem a) ∧
      cpx (u.core.regs 700) (u.core.regs 701) =
        Tm (recP (n := n) s.intMem k rA) (recP s.intMem k) (zF s.core.mem k β) m S.toFinset)
      (NEWLc k d m + 14 * frameS k d m + 100 + (2 * (3 * (k * d + 2)) ^ m * (STEPb k d m + 2) + 1)) :=
  @LindbladStructLearn.Mach.B.DFS_main
end LindbladStructLearn.Mach.B
