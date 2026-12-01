-- Prove2me | Definitions.hex_ce.hex_38.Def_MonotoneMVJump_CE_Atoms
-- name    : MonotoneMVJump_CE_Atoms
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:55:17.712289+00:00
-- url     : https://prove2.me/theorems/ce3813b0-dc78-507d-91ee-8b194a52ee82
-- title:
--   Finite atom sums and the compensated sum
-- statement:
--   For a random set of atoms with finitely many atoms in each bounded window and marks in $\{d_j\}$, the atoms in $(0,s]$ form a finite set $F_s(\omega)$. Sums over $F_s$ of functions of the mark regroup as $\sum_j g(d_j)\,N(I\times\{d_j\})$, and for any $f$ the compensated sum of $f(u,\omega)|p|$ at level $0$ equals
--   $$\sum_{(u,p)\in F_s(\omega)} f(u,\omega)\,|p|\;-\;m_1\int_0^s f(u,\omega)\,du,\qquad m_1=\int|p|\,\nu(dp).$$
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_ef.hex_64.Def_MonotoneMVJump_CE_Base

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open JacodTodorov10.LLN

variable {Ω : Type*} (N : Ω → Set (ℝ≥0 × ℝ))
  (hfin : ∀ ω (T : ℝ≥0), {q | q ∈ N ω ∧ q.1 ≤ T}.Finite)

/-- the atoms with time in `(0, s]`, as a finset -/
noncomputable def Fs (ω : Ω) (s : ℝ≥0) : Finset (ℝ≥0 × ℝ) :=
  ((hfin ω s).subset (t := {q | q ∈ N ω ∧ 0 < q.1 ∧ q.1 ≤ s})
    (fun _ hq => ⟨hq.1, hq.2.2⟩)).toFinset

lemma mem_Fs {ω : Ω} {s : ℝ≥0} {q : ℝ≥0 × ℝ} :
    q ∈ Fs N hfin ω s ↔ q ∈ N ω ∧ 0 < q.1 ∧ q.1 ≤ s := by
  unfold Fs; rw [Set.Finite.mem_toFinset]; rfl

/-- grouping a finite atom sum by marks -/
lemma sum_eq_tsum_cnt (hmark : ∀ ω q, q ∈ N ω → q.2 ∈ Set.range d) (ω : Ω)
    (F : Finset (ℝ≥0 × ℝ)) (I : Set ℝ≥0) (hF : ∀ q, q ∈ F ↔ q ∈ N ω ∧ q.1 ∈ I)
    (g : ℝ → ℝ≥0∞) :
    ∑ q ∈ F, g q.2 = ∑' j, g (d j) * cnt N ω (I ×ˢ {d j}) := by
  classical
  have hc : ∀ j, cnt N ω (I ×ˢ {d j}) = ((F.filter (fun q => q.2 = d j)).card : ℝ≥0∞) := by
    intro j
    unfold cnt
    have : N ω ∩ I ×ˢ {d j} = ↑(F.filter (fun q => q.2 = d j)) := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Finset.coe_filter,
        Set.mem_setOf_eq, hF]
      tauto
    rw [this, Set.encard_coe_eq_coe_finsetCard]
    rfl
  simp_rw [hc, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨j0, hj0⟩ := hmark ω q ((hF q).mp hq).1
  have : ∀ j, g (d j) * ((if q.2 = d j then 1 else 0 : ℕ) : ℝ≥0∞)
      = if j = j0 then g q.2 else 0 := by
    intro j
    by_cases hj : j = j0
    · subst hj; simp [hj0]
    · have : q.2 ≠ d j := fun h => hj (d_injective (h ▸ hj0.symm) |>.symm ▸ rfl)
      simp [hj, this]
  simp_rw [this]
  rw [tsum_ite_eq]


/-- the compensated sum of `f(u) |p|` at level `0` -/
lemma compSum_eval (f : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    compSum nu N (fun ω u p => if (0 : ℝ≥0) < u then f u ω * |p| else 0) 0 s ω
      = ∑ q ∈ Fs N hfin ω s, f q.1 ω * |q.2| - m1 * ∫ u in (0 : ℝ)..(s : ℝ), f u.toNNReal ω := by
  unfold compSum
  congr 1
  · have hsum : ∑ q ∈ Fs N hfin ω s, f q.1 ω * |q.2|
        = ∑ q ∈ Fs N hfin ω s, (if (0 : ℝ≥0) < q.1 then f q.1 ω * |q.2| else 0) :=
      Finset.sum_congr rfl fun q hq => (if_pos ((mem_Fs N hfin).mp hq).2.1).symm
    rw [hsum]
    refine finsum_mem_eq_sum_of_inter_support_eq
      (fun p : ℝ≥0 × ℝ => if (0 : ℝ≥0) < p.1 then f p.1 ω * |p.2| else 0) ?_
    ext q
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Function.mem_support, Finset.mem_coe, mem_Fs]
    constructor
    · rintro ⟨⟨hN, hs, _⟩, hne⟩
      refine ⟨⟨hN, ?_, hs⟩, hne⟩
      by_contra h
      exact hne (if_neg h)
    · rintro ⟨⟨hN, hpos, hs⟩, hne⟩
      exact ⟨⟨hN, hs, abs_pos.mpr hne⟩, hne⟩
  · have hH : ∀ (u : ℝ≥0) (z : ℝ),
        (if (0 : ℝ) < |if (0 : ℝ≥0) < u then f u ω * |z| else 0|
          then (if (0 : ℝ≥0) < u then f u ω * |z| else 0) else 0)
        = if (0 : ℝ≥0) < u then f u ω * |z| else 0 := by
      intro u z
      generalize (if (0 : ℝ≥0) < u then f u ω * |z| else 0) = v
      by_cases h : (0 : ℝ) < |v|
      · rw [if_pos h]
      · rw [if_neg h]; exact (abs_nonpos_iff.mp (not_lt.mp h)).symm
    simp_rw [hH]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u hu
    rw [Set.uIoc_of_le (NNReal.coe_nonneg s)] at hu
    have hu0 : (0 : ℝ≥0) < u.toNNReal := Real.toNNReal_pos.mpr hu.1
    simp only [if_pos hu0]
    rw [integral_const_mul, m1, mul_comm]

end MonotoneMVJump.Compare.CE


