-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.subcritical_totalHop
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:55:21.260666+00:00
-- url     : https://prove2.me/submissions/bb06b9d3-061e-446b-837f-e796505d9b13

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel
import Theorems.hex_43.hex_45.Thm_ExactDynamicSSSP_ExpectedUpdate_reachable_inv

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal


namespace ExactDynamicSSSP.ExpectedUpdate.PK

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem descFact_ineq (j N : ℕ) (hjN : j ≤ N) :
    ∀ k : ℕ, j.descFactorial k * N ^ k ≤ N.descFactorial k * j ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h2 : (j - k) * N ≤ (N - k) * j := by
      rcases le_or_gt k j with h | h
      · have : (j - k) * N + k * N = j * N := by rw [← Nat.add_mul, Nat.sub_add_cancel h]
        have : (N - k) * j + k * j = N * j := by rw [← Nat.add_mul, Nat.sub_add_cancel (h.trans hjN)]
        have : k * j ≤ k * N := Nat.mul_le_mul_left _ hjN
        nlinarith
      · rw [Nat.sub_eq_zero_of_le h.le]; simp
    calc (j - k) * j.descFactorial k * (N ^ k * N)
        = ((j - k) * N) * (j.descFactorial k * N ^ k) := by ring
      _ ≤ ((N - k) * j) * (N.descFactorial k * j ^ k) := Nat.mul_le_mul h2 ih
      _ = (N - k) * N.descFactorial k * (j ^ k * j) := by ring

theorem choose_ineq (j N k : ℕ) (hkj : k ≤ j) (hjN : j ≤ N) :
    (N - k).choose (j - k) * N ^ k ≤ N.choose j * j ^ k := by
  have hcm := Nat.choose_mul (n := N) (k := j) (s := k) hkj
  have hpos : 0 < N.choose k * k.factorial :=
    Nat.mul_pos (Nat.choose_pos (hkj.trans hjN)) (Nat.factorial_pos k)
  have hd := descFact_ineq j N hjN k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hd
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc (N - k).choose (j - k) * N ^ k * (N.choose k * k.factorial)
      = N.choose j * (k.factorial * j.choose k * N ^ k) := by
        rw [show (N - k).choose (j - k) * N ^ k * (N.choose k * k.factorial)
          = (N.choose k * (N - k).choose (j - k)) * (k.factorial * N ^ k) by ring, ← hcm]; ring
    _ ≤ N.choose j * (k.factorial * N.choose k * j ^ k) := Nat.mul_le_mul_left _ hd
    _ = N.choose j * j ^ k * (N.choose k * k.factorial) := by ring

theorem card_filter_superset {α : Type*} [DecidableEq α] (U A : Finset α) (hA : A ⊆ U) (j : ℕ)
    (hkj : A.card ≤ j) :
    ((U.powersetCard j).filter (fun S => A ⊆ S)).card = (U.card - A.card).choose (j - A.card) := by
  rw [← Finset.card_sdiff_of_subset hA, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun S => S \ A) (fun T => T ∪ A) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.mem_coe,
      Finset.mem_filter] at hS ⊢
    refine ⟨Finset.sdiff_subset_sdiff hS.1.1 le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.mem_coe,
      Finset.mem_filter] at hT ⊢
    have hdis : Disjoint T A := by
      rw [Finset.disjoint_left]; intro a ha haA
      have := hT.1 ha; simp at this; exact this.2 haA
    refine ⟨⟨Finset.union_subset (hT.1.trans Finset.sdiff_subset) hA, ?_⟩,
      Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdis, hT.2]; omega
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.mem_coe,
      Finset.mem_filter] at hS
    exact Finset.sdiff_union_of_subset hS.2
  · intro T hT
    simp only [Finset.mem_powersetCard, Finset.mem_coe] at hT
    ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · intro h; refine ⟨Or.inl h, ?_⟩
      have := hT.1 h; simp at this; exact this.2

theorem card_offDiagPairs : (offDiagPairs n).card = numPairs n := by
  unfold offDiagPairs numPairs
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

theorem arcSets_eq (j : ℕ) :
    arcSetsOfSize n j = ↑((offDiagPairs n).powersetCard j) := by
  ext S; simp [arcSetsOfSize, Finset.mem_powersetCard]

/-- A fixed `k`-set of off-diagonal pairs is contained in a uniform `j`-set with probability
at most `(j/N)^k`. -/
theorem uniform_superset_le (j : ℕ) (hj : j ≤ numPairs n) (A : Finset (Fin n × Fin n))
    (hA : A ⊆ offDiagPairs n) :
    uniformOn (arcSetsOfSize n j) {S | A ⊆ S} ≤
      ENNReal.ofReal (((j : ℝ) / numPairs n) ^ A.card) := by
  classical
  set U := offDiagPairs n
  set N := numPairs n
  have hUc : U.card = N := card_offDiagPairs
  rw [arcSets_eq]
  have hmeas : MeasurableSet (↑(U.powersetCard j) : Set (Finset (Fin n × Fin n))) :=
    (Set.to_countable _).measurableSet
  have hset : (↑(U.powersetCard j) : Set (Finset (Fin n × Fin n))) ∩ {S | A ⊆ S} =
      ↑((U.powersetCard j).filter (fun S => A ⊆ S)) := by
    ext S; simp
  have hre : uniformOn (↑(U.powersetCard j) : Set (Finset (Fin n × Fin n))) {S | A ⊆ S} =
      uniformOn (↑(U.powersetCard j) : Set (Finset (Fin n × Fin n)))
        ↑((U.powersetCard j).filter (fun S => A ⊆ S)) := by
    rw [uniformOn, ← cond_inter_self hmeas, hset]
  rw [hre]
  rw [uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  rcases lt_or_ge j A.card with hlt | hkj
  · have : (U.powersetCard j).filter (fun S => A ⊆ S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS hAS
      rw [Finset.mem_powersetCard] at hS
      have := Finset.card_le_card hAS; omega
    rw [this]; simp
  rw [card_filter_superset U A hA j hkj, Finset.card_powersetCard, hUc]
  set k := A.card
  have hNj : 0 < N.choose j := Nat.choose_pos hj
  have hci := choose_ineq j N k hkj hj
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0]; simp only [Nat.sub_zero, Nat.choose_zero_right, pow_zero, ENNReal.ofReal_one]
    exact ENNReal.div_self_le_one
  have hN : 0 < N := lt_of_lt_of_le (lt_of_lt_of_le hkpos hkj) hj
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hNj)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow, div_le_div_iff₀ (by exact_mod_cast hNj) (by positivity)]
  rw [mul_comm ((j:ℝ) ^ k)]; exact_mod_cast hci

end ExactDynamicSSSP.ExpectedUpdate.PK


namespace ExactDynamicSSSP.ExpectedUpdate.PK

open ExactDynamicSSSP.ExpectedUpdate

/-- `ψ_m(u) = (u/C)^m/m!` for `u ≥ 0`, and `0` for `u < 0`. -/
noncomputable def psi (C : ℝ) (m : ℕ) (u : ℝ) : ℝ≥0∞ :=
  if 0 ≤ u then ENNReal.ofReal ((u / C) ^ m / (m.factorial : ℝ)) else 0

theorem unifIco_prob {C : ℝ} (hC : 0 < C) : IsProbabilityMeasure (unifIco C) :=
  cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Ico, hC]) (by simp [Real.volume_Ico])

theorem integral_simplex_step (C : ℝ) (m : ℕ) (t : ℝ) :
    ∫ y in (0 : ℝ)..t, ((t - y) / C) ^ m / (m.factorial : ℝ) =
      t ^ (m + 1) / (C ^ m * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => (x / C) ^ m / (m.factorial : ℝ)) t]
  simp only [sub_self, sub_zero]
  simp_rw [div_pow]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div, integral_pow]
  push_cast
  field_simp
  ring

theorem psi_step {C : ℝ} (hC : 0 < C) (m : ℕ) (t : ℝ) :
    ∫⁻ y, psi C m (t - max y 0) ∂(unifIco C) ≤ psi C (m + 1) t := by
  by_cases ht : 0 ≤ t
  · have hmeasI : MeasurableSet (Set.Ico (0 : ℝ) C) := measurableSet_Ico
    change ∫⁻ y, psi C m (t - max y 0) ∂((volume (Set.Ico (0:ℝ) C))⁻¹ •
      volume.restrict (Set.Ico (0:ℝ) C)) ≤ _
    rw [lintegral_smul_measure, Real.volume_Ico, sub_zero]
    have h1 : ∫⁻ y in Set.Ico (0:ℝ) C, psi C m (t - max y 0) ≤
        ∫⁻ y in Set.Ioc (0:ℝ) t, ENNReal.ofReal (((t - y) / C) ^ m / (m.factorial : ℝ)) := by
      rw [setLIntegral_congr (Ioc_ae_eq_Icc (μ := volume)), ← lintegral_indicator hmeasI,
        ← lintegral_indicator measurableSet_Icc]
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ Set.Ico (0:ℝ) C
      · rw [Set.indicator_of_mem hy]
        have hy0 : max y 0 = y := max_eq_left hy.1
        rw [hy0]
        by_cases hyt : y ≤ t
        · rw [Set.indicator_of_mem (show y ∈ Set.Icc (0:ℝ) t from ⟨hy.1, hyt⟩)]
          unfold psi; rw [if_pos (by linarith)]
        · unfold psi; rw [if_neg (by linarith)]; exact zero_le
      · rw [Set.indicator_of_notMem hy]; exact zero_le
    have h2 : ∫⁻ y in Set.Ioc (0:ℝ) t, ENNReal.ofReal (((t - y) / C) ^ m / (m.factorial : ℝ)) =
        ENNReal.ofReal (t ^ (m + 1) / (C ^ m * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le ht,
        integral_simplex_step C m t]
      · exact (Continuous.integrableOn_Ioc (by fun_prop))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have : 0 ≤ t - y := by linarith [hy.2]
        positivity
    calc (ENNReal.ofReal C)⁻¹ * ∫⁻ y in Set.Ico (0:ℝ) C, psi C m (t - max y 0)
        ≤ (ENNReal.ofReal C)⁻¹ *
            ENNReal.ofReal (t ^ (m + 1) / (C ^ m * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) := by
          rw [← h2]; gcongr
      _ = psi C (m + 1) t := by
          unfold psi; rw [if_pos ht, ← ENNReal.ofReal_inv_of_pos hC,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Nat.factorial_succ]; push_cast
          rw [div_pow]
          field_simp
          ring
  · have : ∀ y : ℝ, psi C m (t - max y 0) = 0 := by
      intro y; unfold psi; rw [if_neg]; have := le_max_right y 0; linarith
    simp only [this, lintegral_zero]; exact zero_le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem simplex_marg {C : ℝ} (hC : 0 < C) (P : Finset ι) (t : ℝ) (V : Finset ι) :
    ∀ x : ι → ℝ, lmarginal (fun _ : ι => unifIco C) V
      (Set.indicator {z : ι → ℝ | ∑ i ∈ P, max (z i) 0 ≤ t} 1) x ≤
      psi C (P ∩ V).card (t - ∑ i ∈ P \ V, max (x i) 0) := by
  haveI := unifIco_prob hC
  have hf : Measurable (Set.indicator {z : ι → ℝ | ∑ i ∈ P, max (z i) 0 ≤ t}
      (1 : (ι → ℝ) → ℝ≥0∞)) := by
    apply Measurable.indicator measurable_const
    exact measurableSet_le (Finset.measurable_sum _ (fun i _ =>
      (measurable_pi_apply i).max measurable_const)) measurable_const
  induction V using Finset.induction_on with
  | empty =>
    intro x
    rw [lmarginal_empty]
    simp only [Finset.inter_empty, Finset.card_empty, Finset.sdiff_empty]
    by_cases h : ∑ i ∈ P, max (x i) 0 ≤ t
    · rw [Set.indicator_of_mem (by exact h)]
      unfold psi; rw [if_pos (by linarith)]; simp
    · rw [Set.indicator_of_notMem (by exact h)]; exact zero_le
  | insert a V ha ih =>
    intro x
    rw [lmarginal_insert _ hf ha]
    calc ∫⁻ y, lmarginal (fun _ : ι => unifIco C) V
          (Set.indicator {z : ι → ℝ | ∑ i ∈ P, max (z i) 0 ≤ t} 1) (Function.update x a y)
          ∂(unifIco C)
        ≤ ∫⁻ y, psi C (P ∩ V).card
            (t - ∑ i ∈ P \ V, max (Function.update x a y i) 0) ∂(unifIco C) :=
          lintegral_mono (fun y => ih _)
      _ ≤ psi C (P ∩ insert a V).card (t - ∑ i ∈ P \ insert a V, max (x i) 0) := by
        by_cases haP : a ∈ P
        · have hPV : P \ V = insert a (P \ insert a V) := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2⟩; by_cases hia : i = a
              · exact Or.inl hia
              · exact Or.inr ⟨h1, by tauto⟩
            · rintro (h | ⟨h1, h2⟩)
              · subst h; exact ⟨haP, ha⟩
              · exact ⟨h1, by tauto⟩
          have hcard : (P ∩ insert a V).card = (P ∩ V).card + 1 := by
            rw [Finset.inter_insert_of_mem haP, Finset.card_insert_of_notMem]
            simp [ha]
          rw [hcard]
          have hsum : ∀ y, ∑ i ∈ P \ V, max (Function.update x a y i) 0 =
              max y 0 + ∑ i ∈ P \ insert a V, max (x i) 0 := by
            intro y
            rw [hPV, Finset.sum_insert (by simp), Function.update_self]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            have : i ≠ a := by simp at hi; exact hi.2.1
            rw [Function.update_of_ne this]
          simp_rw [hsum]
          have := psi_step hC (P ∩ V).card (t - ∑ i ∈ P \ insert a V, max (x i) 0)
          simp_rw [sub_add_eq_sub_sub, sub_right_comm t (max _ 0)] at this ⊢
          convert this using 3
        · have hPV : P \ V = P \ insert a V := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rintro (h | h)
              · subst h; exact haP h1
              · exact h2 h
            · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inr h)⟩
          have hcard : P ∩ insert a V = P ∩ V := Finset.inter_insert_of_notMem haP
          rw [hcard]
          have hsum : ∀ y, ∑ i ∈ P \ V, max (Function.update x a y i) 0 =
              ∑ i ∈ P \ insert a V, max (x i) 0 := by
            intro y; rw [hPV]
            apply Finset.sum_congr rfl
            intro i hi
            have : i ≠ a := by simp at hi; exact hi.2.1
            rw [Function.update_of_ne this]
          simp_rw [hsum]
          rw [lintegral_const, measure_univ, mul_one]

/-- Positive-simplex bound: `P(Σ_{i ∈ P} max(w_i, 0) ≤ t) ≤ (t/C)^{|P|}/|P|!` under i.i.d.
`U[0, C)` coordinates. -/
theorem simplex_bound {C : ℝ} (hC : 0 < C) (P : Finset ι) (t : ℝ) :
    (Measure.pi fun _ : ι => unifIco C) {w : ι → ℝ | ∑ i ∈ P, max (w i) 0 ≤ t} ≤
      psi C P.card t := by
  haveI := unifIco_prob hC
  have hm : MeasurableSet {w : ι → ℝ | ∑ i ∈ P, max (w i) 0 ≤ t} :=
    measurableSet_le (Finset.measurable_sum _ (fun i _ =>
      (measurable_pi_apply i).max measurable_const)) measurable_const
  rw [← lintegral_indicator_one hm, lintegral_eq_lmarginal_univ 0]
  have := simplex_marg hC P t Finset.univ 0
  simpa using this

end ExactDynamicSSSP.ExpectedUpdate.PK

namespace ExactDynamicSSSP.ExpectedUpdate.PK

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem graph_adj (g : Sample n) (x y : Fin n) :
    g.graph.Adj x y ↔ (x, y) ∈ g.1 ∧ x ≠ y := by
  unfold WDigraph.Adj Sample.graph
  dsimp only
  by_cases h : (x, y) ∈ g.1 ∧ x ≠ y
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

theorem graph_ewt (g : Sample n) {x y : Fin n} (h : g.graph.Adj x y) :
    g.graph.ewt x y = ENNReal.ofReal (g.2 (x, y)) := by
  rw [graph_adj] at h
  unfold WDigraph.ewt Sample.graph
  dsimp only
  rw [if_pos h]; rfl

theorem ofReal_max_zero (r : ℝ) : ENNReal.ofReal (max r 0) = ENNReal.ofReal r := by
  rcases le_total r 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- The arcs of a vertex sequence. -/
def arcsOf {k : ℕ} (f : Fin (k + 1) → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i : Fin k => (f i.castSucc, f i.succ))

theorem arcMap_inj {k : ℕ} {f : Fin (k + 1) → Fin n} (hf : Function.Injective f) :
    Function.Injective (fun i : Fin k => (f i.castSucc, f i.succ)) := by
  intro i i' h
  have := hf (Prod.mk.inj h).1
  exact Fin.castSucc_injective _ this

theorem card_arcsOf {k : ℕ} {f : Fin (k + 1) → Fin n} (hf : Function.Injective f) :
    (arcsOf f).card = k := by
  unfold arcsOf
  rw [Finset.card_image_of_injective _ (arcMap_inj hf), Finset.card_univ, Fintype.card_fin]

theorem arcsOf_offDiag {k : ℕ} {f : Fin (k + 1) → Fin n} (hf : Function.Injective f) :
    arcsOf f ⊆ offDiagPairs n := by
  intro e he
  unfold arcsOf at he
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨i, rfl⟩ := he
  unfold offDiagPairs
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and]
  intro h
  exact absurd (hf h) (Fin.castSucc_lt_succ (i := i)).ne

theorem gnm_prod {C : ℝ} (hC : 0 < C) (j : ℕ) (T : Set (Finset (Fin n × Fin n))) (W : Set (Fin n × Fin n → ℝ)) :
    gnm n C j (T ×ˢ W) = uniformOn (arcSetsOfSize n j) T * (Measure.pi fun _ => unifIco C) W := by
  haveI := unifIco_prob hC
  unfold gnm
  exact Measure.prod_prod T W

/-- All arcs of a fixed injective sequence are present with probability `≤ (j/N)^k`. -/
theorem gnm_arcs_le {C : ℝ} (hC : 0 < C) {j : ℕ} (hj : j ≤ numPairs n) {k : ℕ}
    {f : Fin (k + 1) → Fin n} (hf : Function.Injective f) :
    gnm n C j (Prod.fst ⁻¹' {S | arcsOf f ⊆ S}) ≤ ENNReal.ofReal (((j : ℝ) / numPairs n) ^ k) := by
  haveI := unifIco_prob hC
  rw [← Set.prod_univ, gnm_prod hC, measure_univ, mul_one]
  have := uniform_superset_le j hj (arcsOf f) (arcsOf_offDiag hf)
  rwa [card_arcsOf hf] at this

theorem event_arcs_sub {k : ℕ} (f : Fin (k + 1) → Fin n) :
    {g : Sample n | ∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ)} ⊆
      Prod.fst ⁻¹' {S | arcsOf f ⊆ S} := by
  intro g hg e he
  unfold arcsOf at he
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨i, rfl⟩ := he
  exact ((graph_adj g _ _).1 (hg i)).1

/-- The weighted path event is contained in a product event. -/
theorem event_wpath_sub {k : ℕ} {f : Fin (k + 1) → Fin n} (hf : Function.Injective f)
    {t : ℝ} (ht : 0 ≤ t) :
    {g : Sample n | (∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ)) ∧
        ∑ i : Fin k, g.graph.ewt (f i.castSucc) (f i.succ) ≤ ENNReal.ofReal t} ⊆
      {S | arcsOf f ⊆ S} ×ˢ {w | ∑ e ∈ arcsOf f, max (w e) 0 ≤ t} := by
  rintro g ⟨hadj, hw⟩
  refine ⟨event_arcs_sub f hadj, ?_⟩
  simp only [Set.mem_ofPred_eq]
  unfold arcsOf
  rw [Finset.sum_image (fun i _ i' _ h => arcMap_inj hf h)]
  have : ∑ i : Fin k, g.graph.ewt (f i.castSucc) (f i.succ) =
      ENNReal.ofReal (∑ i : Fin k, max (g.2 (f i.castSucc, f i.succ)) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [graph_ewt g (hadj i), ofReal_max_zero]
  rw [this, ENNReal.ofReal_le_ofReal_iff ht] at hw
  exact hw

theorem gnm_wpath_le {C : ℝ} (hC : 0 < C) {j : ℕ} (hj : j ≤ numPairs n) {k : ℕ}
    {f : Fin (k + 1) → Fin n} (hf : Function.Injective f) {t : ℝ} (ht : 0 ≤ t) :
    gnm n C j ({S | arcsOf f ⊆ S} ×ˢ {w | ∑ e ∈ arcsOf f, max (w e) 0 ≤ t}) ≤
      ENNReal.ofReal (((j : ℝ) / numPairs n) ^ k) * psi C k t := by
  rw [gnm_prod hC]
  have h1 := uniform_superset_le j hj (arcsOf f) (arcsOf_offDiag hf)
  have h2 := simplex_bound hC (arcsOf f) t
  rw [card_arcsOf hf] at h1 h2
  exact mul_le_mul' h1 h2

theorem measurableSet_wpath {k : ℕ} (f : Fin (k + 1) → Fin n) (t : ℝ) :
    MeasurableSet ({S | arcsOf f ⊆ S} ×ˢ {w | ∑ e ∈ arcsOf f, max (w e) 0 ≤ t} :
      Set (Sample n)) :=
  ((Set.to_countable _).measurableSet).prod
    (measurableSet_le (Finset.measurable_sum _ (fun i _ =>
      (measurable_pi_apply i).max measurable_const)) measurable_const)

theorem measurableSet_arcs {k : ℕ} (f : Fin (k + 1) → Fin n) :
    MeasurableSet (Prod.fst ⁻¹' {S | arcsOf f ⊆ S} : Set (Sample n)) :=
  measurable_fst ((Set.to_countable _).measurableSet)

/-- Number of injective sequences from `s`. -/
theorem card_injSeq_le (s : Fin n) (k : ℕ) :
    (Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s)).card ≤
      (n - 1) ^ k := by
  classical
  have hcard : (Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin n)).erase s)).card =
      (n - 1) ^ k := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun f i => f i.succ)
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    intro i h
    rw [← hf.2] at h
    exact absurd (hf.1 h) (Fin.succ_ne_zero i)
  · intro f hf f' hf' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf hf'
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hf.2, hf'.2]
    · exact congrFun h i

theorem nm1_mul_le (n j : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) - 1) * ((j : ℝ) / numPairs n) ≤ (j : ℝ) / n := by
  unfold numPairs
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this; simp
  · have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    have : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h
      linarith
    have hn0 : (0 : ℝ) < n := by linarith
    apply le_of_eq
    field_simp

theorem simple_paths_first_moment' {n : ℕ} (C : ℝ) (hC : 0 < C) (s : Fin n) (j k : ℕ)
    (hj : j ≤ numPairs n) :
    ∫⁻ g, ((Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s ∧
        ∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ))).card : ℝ≥0∞) ∂(gnm n C j) ≤
      ENNReal.ofReal (((j : ℝ) / n) ^ k) := by
  classical
  set F := Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s)
  have hpt : ∀ g : Sample n,
      ((Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s ∧
        ∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ))).card : ℝ≥0∞) ≤
      ∑ f ∈ F, (Prod.fst ⁻¹' {S | arcsOf f ⊆ S} : Set (Sample n)).indicator 1 g := by
    intro g
    have : (Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s ∧
        ∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ))) =
        F.filter (fun f => ∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ)) := by
      rw [Finset.filter_filter]; simp only [and_assoc]
    rw [this, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro f _
    split_ifs with h
    · rw [Set.indicator_of_mem (event_arcs_sub f h)]; simp
    · simp
  calc _ ≤ ∫⁻ g, ∑ f ∈ F, (Prod.fst ⁻¹' {S | arcsOf f ⊆ S} : Set (Sample n)).indicator 1 g
          ∂(gnm n C j) := lintegral_mono hpt
    _ = ∑ f ∈ F, gnm n C j (Prod.fst ⁻¹' {S | arcsOf f ⊆ S}) := by
        rw [lintegral_finsetSum _ (fun f _ => (measurable_one.indicator (measurableSet_arcs f)))]
        apply Finset.sum_congr rfl
        intro f _
        exact lintegral_indicator_one (measurableSet_arcs f)
    _ ≤ ∑ f ∈ F, ENNReal.ofReal (((j : ℝ) / numPairs n) ^ k) := by
        apply Finset.sum_le_sum
        intro f hf
        simp only [F, Finset.mem_filter] at hf
        exact gnm_arcs_le hC hj hf.2.1
    _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (((j : ℝ) / numPairs n) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n - 1) ^ k : ℕ) * ENNReal.ofReal (((j : ℝ) / numPairs n) ^ k) := by
        gcongr; exact card_injSeq_le s k
    _ ≤ ENNReal.ofReal (((j : ℝ) / n) ^ k) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact s.elim0)
        rw [Nat.cast_pow, ← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        have := nm1_mul_le n j hn
        rwa [Nat.cast_sub hn, Nat.cast_one]

end ExactDynamicSSSP.ExpectedUpdate.PK


namespace ExactDynamicSSSP.ExpectedUpdate.S62

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem anc_succ (par : Fin n → Option (Fin n)) (x : Fin n) (k : ℕ) :
    anc par x (k + 1) = (anc par x k).bind par := rfl

theorem anc_add (par : Fin n → Option (Fin n)) (x : Fin n) (k m : ℕ) :
    anc par x (k + m) = (anc par x k).bind (fun y => anc par y m) := by
  induction m with
  | zero => cases anc par x k <;> simp [anc]
  | succ m ih =>
    rw [← Nat.add_assoc, anc_succ, ih]
    cases anc par x k <;> rfl

theorem anc_none_mono (par : Fin n → Option (Fin n)) (x : Fin n) {k j : ℕ}
    (h : anc par x k = none) (hkj : k ≤ j) : anc par x j = none := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
  rw [anc_add, h]; rfl

theorem anc_isSome_of_le (par : Fin n → Option (Fin n)) (x : Fin n) {k j : ℕ}
    (h : (anc par x j).isSome) (hkj : k ≤ j) : (anc par x k).isSome := by
  by_contra hc
  rw [Option.not_isSome_iff_eq_none] at hc
  rw [anc_none_mono par x hc hkj] at h
  simp at h

theorem treeDepth_spec (par : Fin n → Option (Fin n)) (s x : Fin n)
    (h : ∃ k, anc par x k = some s) : anc par x (treeDepth par s x) = some s :=
  Nat.sInf_mem (s := {k | anc par x k = some s}) h

theorem treeDepth_le (par : Fin n → Option (Fin n)) (s x : Fin n) {k : ℕ}
    (h : anc par x k = some s) : treeDepth par s x ≤ k :=
  Nat.sInf_le (s := {k | anc par x k = some s}) h

theorem anc_ne_of_lt_treeDepth (par : Fin n → Option (Fin n)) (s x : Fin n) {k : ℕ}
    (h : k < treeDepth par s x) : anc par x k ≠ some s := by
  intro hk; exact absurd (treeDepth_le par s x hk) (Nat.not_le.mpr h)

theorem treeDepth_eq_zero_of_not (par : Fin n → Option (Fin n)) (s x : Fin n)
    (h : ¬ ∃ k, anc par x k = some s) : treeDepth par s x = 0 := by
  have : {k | anc par x k = some s} = ∅ := by
    ext k; exact ⟨fun hk => (h ⟨k, hk⟩).elim, fun hk => hk.elim⟩
  unfold treeDepth; rw [this, Nat.sInf_empty]

/-- Beyond the root the ancestor chain is `none`. -/
theorem anc_none_of_gt (par : Fin n → Option (Fin n)) (s x : Fin n) (hs : par s = none)
    {d k : ℕ} (hd : anc par x d = some s) (hk : d < k) : anc par x k = none := by
  have h1 : anc par x (d + 1) = none := by rw [anc_succ, hd]; exact hs
  exact anc_none_mono par x h1 hk

end ExactDynamicSSSP.ExpectedUpdate.S62

open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.QL

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem anc_succ' (par : Fin n → Option (Fin n)) (x : Fin n) (k : ℕ) :
    anc par x (k + 1) = (par x).bind (fun y => anc par y k) := by
  induction k with
  | zero => simp [anc]
  | succ k ih =>
    show (anc par x (k + 1)).bind par = _
    rw [ih]
    cases par x with
    | none => rfl
    | some y => rfl

theorem anc_add (par : Fin n → Option (Fin n)) (x : Fin n) (i m : ℕ) :
    anc par x (i + m) = (anc par x i).bind (fun z => anc par z m) := by
  induction m with
  | zero => cases h : anc par x i <;> simp [anc, h]
  | succ m ih =>
    show (anc par x (i + m)).bind par = _
    rw [ih]
    cases h : anc par x i with
    | none => rfl
    | some z => rfl

theorem anc_none_of_source {s : Fin n} {par : Fin n → Option (Fin n)} (hs : par s = none)
    (k : ℕ) : anc par s (k + 1) = none := by
  rw [anc_succ', hs]; rfl

/-- walkWeight of a snoc. -/
theorem walkWeight_snoc (G : WDigraph n) :
    ∀ (l : List (Fin n)) (y x : Fin n),
      G.walkWeight (l ++ [y, x]) = G.walkWeight (l ++ [y]) + G.ewt y x
  | [], y, x => by simp [WDigraph.walkWeight]
  | [a], y, x => by simp [WDigraph.walkWeight]
  | a :: b :: l, y, x => by
    have := walkWeight_snoc G (b :: l) y x
    simp only [List.cons_append] at this ⊢
    rw [WDigraph.walkWeight, WDigraph.walkWeight, this, add_assoc]

/-- The ancestor list `[anc 0, …, anc D]` (all defined). -/
noncomputable def ancList (par : Fin n → Option (Fin n)) (x : Fin n) : ℕ → List (Fin n)
  | 0 => [x]
  | k + 1 => match par x with
    | none => [x]
    | some y => x :: ancList par y k

/-- Structure of the chain of a vertex whose ancestors reach `s` in exactly `D` steps. -/
theorem chain_facts (G : WDigraph n) (s : Fin n) (par : Fin n → Option (Fin n))
    (hT : IsSPT G s par) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (∀ k < D, anc par x k ≠ some s) →
      (∀ fuel, D ≤ fuel → parentChain par s fuel x = ancList par x D) ∧
      G.IsWalkFrom s x (ancList par x D).reverse ∧
      G.walkWeight (ancList par x D).reverse = G.dist s x ∧
      G.dist s x ≠ ⊤ := by
  intro D
  induction D with
  | zero =>
    intro x hx _
    simp [anc] at hx
    subst hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro fuel _
      cases fuel with
      | zero => simp [parentChain, ancList]
      | succ f => simp [parentChain, ancList]
    · simp [ancList, WDigraph.IsWalkFrom, WDigraph.IsWalk]
    · simp only [ancList, List.reverse_singleton, WDigraph.walkWeight]
      symm
      apply le_antisymm _ (zero_le)
      unfold WDigraph.dist
      exact iInf₂_le_of_le [x] (by simp [WDigraph.IsWalkFrom, WDigraph.IsWalk]) (by simp [WDigraph.walkWeight])
    · intro h
      have : G.dist x x ≤ 0 := by
        unfold WDigraph.dist
        exact iInf₂_le_of_le [x] (by simp [WDigraph.IsWalkFrom, WDigraph.IsWalk]) (by simp [WDigraph.walkWeight])
      rw [h] at this; exact absurd this (by simp)
  | succ D ih =>
    intro x hx hmin
    have hxs : x ≠ s := by
      intro h; exact hmin 0 (Nat.succ_pos _) (by simp [anc, h])
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      have hx' : anc par y D = some s := hx
      have hmin' : ∀ k < D, anc par y k ≠ some s := by
        intro k hk h
        apply hmin (k + 1) (Nat.succ_lt_succ hk)
        rw [anc_succ', hp]; exact h
      obtain ⟨h1, h2, h3, h4⟩ := ih y hx' hmin'
      obtain ⟨w, hw, hd⟩ := hT.tight x y hp
      have hl : ancList par x (D + 1) = x :: ancList par y D := by simp [ancList, hp]
      -- the list for y ends in y? its reverse starts at s and ends at y
      have hylast : (ancList par y D).reverse.getLast? = some y := h2.2.2
      have hne : (ancList par y D).reverse ≠ [] := h2.1.1
      obtain ⟨L, hL⟩ : ∃ L, (ancList par y D).reverse = L ++ [y] := by
        refine ⟨(ancList par y D).reverse.dropLast, ?_⟩
        have := List.dropLast_append_getLast hne
        rw [List.getLast?_eq_some_getLast hne] at hylast
        have hy : (ancList par y D).reverse.getLast hne = y := Option.some.inj hylast
        rw [hy] at this
        exact this.symm
      have hrev : (ancList par x (D + 1)).reverse = L ++ [y, x] := by
        rw [hl, List.reverse_cons, hL]; simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro fuel hf
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        simp only [parentChain, hxs, if_false, hp]
        rw [h1 f (by omega), hl]
      · rw [hrev]
        refine ⟨⟨by simp, ?_⟩, ?_, by simp⟩
        · have hc := h2.1.2
          rw [hL] at hc
          have : (L ++ [y, x]) = (L ++ [y]) ++ [x] := by simp
          rw [this, List.isChain_append]
          refine ⟨hc, by simp, ?_⟩
          intro a ha b hb
          simp at hb ha; subst hb; subst ha
          show (G.wt y x).isSome
          rw [hw]; rfl
        · have := h2.2.1
          rw [hL] at this
          rw [show L ++ [y, x] = (L ++ [y]) ++ [x] by simp, List.head?_append, this]; rfl
      · rw [hrev, walkWeight_snoc, ← hL, h3, hd]
        simp [WDigraph.ewt, hw]
      · rw [hd]; exact ENNReal.add_ne_top.2 ⟨h4, ENNReal.coe_ne_top⟩

/-- Ancestors before the first visit of `s` are distinct. -/
theorem ancList_nodup (s : Fin n) (par : Fin n → Option (Fin n)) (hs : par s = none) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (∀ k < D, anc par x k ≠ some s) →
      (ancList par x D).Nodup ∧ ∀ k ≤ D, ∃ z, anc par x k = some z ∧ z ∈ ancList par x D := by
  intro D
  induction D with
  | zero =>
    intro x _ _
    refine ⟨by simp [ancList], ?_⟩
    intro k hk; obtain rfl : k = 0 := by omega
    exact ⟨x, by simp [anc], by simp [ancList]⟩
  | succ D ih =>
    intro x hx hmin
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      have hmin' : ∀ k < D, anc par y k ≠ some s := by
        intro k hk h
        apply hmin (k + 1) (Nat.succ_lt_succ hk)
        rw [anc_succ', hp]; exact h
      obtain ⟨hnd, hmem⟩ := ih y hx hmin'
      have hl : ancList par x (D + 1) = x :: ancList par y D := by simp [ancList, hp]
      refine ⟨?_, ?_⟩
      · rw [hl]
        refine List.nodup_cons.2 ⟨?_, hnd⟩
        -- if x = anc y k for some k ≤ D then the chain from x cycles and never reaches s in time
        intro hxm
        have : ∃ k ≤ D, anc par y k = some x := by
          clear hmem
          -- elements of ancList are ancestors
          have key : ∀ (D : ℕ) (z w : Fin n), w ∈ ancList par z D → ∃ k ≤ D, anc par z k = some w := by
            intro D
            induction D with
            | zero => intro z w hw; simp [ancList] at hw; exact ⟨0, le_refl _, by simp [anc, hw]⟩
            | succ D ih2 =>
              intro z w hw
              cases hz : par z with
              | none => simp [ancList, hz] at hw; exact ⟨0, by omega, by simp [anc, hw]⟩
              | some z' =>
                simp only [ancList, hz, List.mem_cons] at hw
                rcases hw with hw | hw
                · exact ⟨0, by omega, by simp [anc, hw]⟩
                · obtain ⟨k, hk, hk'⟩ := ih2 z' w hw
                  exact ⟨k + 1, by omega, by rw [anc_succ', hz]; exact hk'⟩
          exact key D y x hxm
        obtain ⟨k, hk, hkx⟩ := this
        -- anc x (k+1) = some x, so anc x (D+1) = anc x (D+1 - (k+1)) ... contradiction with minimality
        have hper : anc par x (k + 1) = some x := by rw [anc_succ', hp]; exact hkx
        have hsD : anc par x (D + 1) = some s := by rw [anc_succ', hp]; exact hx
        have : anc par x (D + 1 - (k + 1)) = some s := by
          have e : D + 1 = (k + 1) + (D + 1 - (k + 1)) := by omega
          rw [e, anc_add, hper] at hsD
          simpa using hsD
        exact hmin _ (by omega) this
      · intro k hk
        cases k with
        | zero => exact ⟨x, by simp [anc], by rw [hl]; simp⟩
        | succ k =>
          obtain ⟨z, hz, hzm⟩ := hmem k (by omega)
          exact ⟨z, by rw [anc_succ', hp]; exact hz, by rw [hl]; exact List.mem_cons_of_mem _ hzm⟩

end ExactDynamicSSSP.ExpectedUpdate.QL

namespace ExactDynamicSSSP.ExpectedUpdate.QL
open ExactDynamicSSSP.ExpectedUpdate
variable {n : ℕ}

theorem ancList_length (par : Fin n → Option (Fin n)) (s : Fin n) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (ancList par x D).length = D + 1 := by
  intro D
  induction D with
  | zero => intro x _; simp [ancList]
  | succ D ih =>
    intro x hx
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      simp [ancList, hp, ih y hx]

end ExactDynamicSSSP.ExpectedUpdate.QL

open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GWalk

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem adj_iff_ewt_ne_top (G : WDigraph n) (x y : Fin n) : G.Adj x y ↔ G.ewt x y ≠ ⊤ := by
  unfold WDigraph.Adj WDigraph.ewt
  rcases h : G.wt x y with _ | w
  · simp only [Option.isSome_none, Bool.false_eq_true, ne_eq, not_true_eq_false]
  · simp only [Option.isSome_some, ne_eq, true_iff]; exact ENNReal.coe_ne_top

theorem ewt_of_wt (G : WDigraph n) {x y : Fin n} {w : ℝ≥0} (h : G.wt x y = some w) :
    G.ewt x y = (w : ℝ≥0∞) := by
  unfold WDigraph.ewt; rw [h]

theorem adj_of_wt (G : WDigraph n) {x y : Fin n} {w : ℝ≥0} (h : G.wt x y = some w) :
    G.Adj x y := by
  unfold WDigraph.Adj; rw [h]; rfl

theorem walkWeight_cons_cons (G : WDigraph n) (x y : Fin n) (l : List (Fin n)) :
    G.walkWeight (x :: y :: l) = G.ewt x y + G.walkWeight (y :: l) := rfl

theorem isWalkFrom_singleton (G : WDigraph n) (a b c : Fin n) :
    G.IsWalkFrom a b [c] ↔ a = c ∧ b = c := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_singleton,
    Option.some.injEq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by simp, List.isChain_singleton _⟩, h1.symm, h2.symm⟩

theorem isWalkFrom_cons_cons (G : WDigraph n) (a b c d : Fin n) (l : List (Fin n)) :
    G.IsWalkFrom a b (c :: d :: l) ↔ a = c ∧ G.Adj c d ∧ G.IsWalkFrom d b (d :: l) := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_cons_cons,
    Option.some.injEq, List.isChain_cons_cons, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3.symm, h1, h2, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, h3⟩, h1.symm, h4⟩

theorem walk_ne_nil {G : WDigraph n} {a b : Fin n} {l : List (Fin n)}
    (h : G.IsWalkFrom a b l) : l ≠ [] := h.1.1

theorem walk_eq_cons {G : WDigraph n} {a b : Fin n} {l : List (Fin n)}
    (h : G.IsWalkFrom a b l) : ∃ t, l = a :: t := by
  cases l with
  | nil => exact absurd rfl (walk_ne_nil h)
  | cons c t =>
    have : c = a := by simpa using h.2.1
    exact ⟨t, by rw [this]⟩

theorem dist_le (G : WDigraph n) {a b : Fin n} {l : List (Fin n)} (h : G.IsWalkFrom a b l) :
    G.dist a b ≤ G.walkWeight l :=
  iInf₂_le l h

theorem walkWeight_le_cons (G : WDigraph n) (a : Fin n) (m : List (Fin n)) :
    G.walkWeight m ≤ G.walkWeight (a :: m) := by
  cases m with
  | nil => simp [WDigraph.walkWeight]
  | cons b m => rw [walkWeight_cons_cons]; exact le_add_self

theorem walkWeight_le_append (G : WDigraph n) (p q : List (Fin n)) :
    G.walkWeight q ≤ G.walkWeight (p ++ q) := by
  induction p with
  | nil => simp
  | cons a p ih => exact ih.trans (walkWeight_le_cons G a (p ++ q))

/-- Suffix of a walk starting at an occurrence of `c`. -/
theorem isWalkFrom_suffix (G : WDigraph n) {a b c : Fin n} (q : List (Fin n)) :
    ∀ (p : List (Fin n)), G.IsWalkFrom a b (p ++ c :: q) → G.IsWalkFrom c b (c :: q) := by
  intro p
  induction p generalizing a with
  | nil => intro h; exact ⟨h.1, rfl, h.2.2⟩
  | cons d p ih =>
    intro h
    cases p with
    | nil => exact ((isWalkFrom_cons_cons G a b d c q).1 h).2.2
    | cons e p =>
      have h' := ((isWalkFrom_cons_cons G a b d e (p ++ c :: q)).1 h).2.2
      exact ih h'

/-- Appending an arc at the end of a walk. -/
theorem isWalkFrom_append_single (G : WDigraph n) {b c : Fin n} (hbc : G.Adj b c) :
    ∀ (l : List (Fin n)) (a : Fin n), G.IsWalkFrom a b l →
      G.IsWalkFrom a c (l ++ [c]) ∧ G.walkWeight (l ++ [c]) = G.walkWeight l + G.ewt b c := by
  intro l
  induction l with
  | nil => intro a h; exact absurd rfl (walk_ne_nil h)
  | cons d l ih =>
    intro a h
    cases l with
    | nil =>
      obtain ⟨h1, h2⟩ := (isWalkFrom_singleton G a b d).1 h
      subst h1 h2
      exact ⟨(isWalkFrom_cons_cons G _ _ _ _ []).2 ⟨rfl, hbc, (isWalkFrom_singleton G _ _ _).2 ⟨rfl, rfl⟩⟩,
        by simp [WDigraph.walkWeight]⟩
    | cons e l =>
      obtain ⟨rfl, hde, hw⟩ := (isWalkFrom_cons_cons G a b d e l).1 h
      obtain ⟨h1, h2⟩ := ih e hw
      refine ⟨(isWalkFrom_cons_cons G a c a e (l ++ [c])).2 ⟨rfl, hde, h1⟩, ?_⟩
      change G.ewt a e + G.walkWeight ((e :: l) ++ [c]) = G.ewt a e + G.walkWeight (e :: l) + G.ewt b c
      rw [h2, add_assoc]

/-- Triangle inequality: `d(a,c) ≤ d(a,b) + w(b,c)`. -/
theorem dist_le_dist_add_ewt (G : WDigraph n) (a b c : Fin n) :
    G.dist a c ≤ G.dist a b + G.ewt b c := by
  by_cases hbc : G.Adj b c
  · unfold WDigraph.dist
    rw [ENNReal.iInf_add]
    refine le_iInf fun l => ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hl => ?_
    obtain ⟨h1, h2⟩ := isWalkFrom_append_single G hbc l a hl
    rw [← h2]
    exact iInf₂_le (l ++ [c]) h1
  · rw [(adj_iff_ewt_ne_top G b c).not, not_not] at hbc
    rw [hbc]; simp

end ExactDynamicSSSP.ExpectedUpdate.GWalk

namespace ExactDynamicSSSP.ExpectedUpdate.PK

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem relaxArc_graph (allowed : Bool) (x y : Fin n)
    (acc : DS n × ℕ × Finset (Fin n) × Finset (Fin n × Fin n)) :
    (relaxArc allowed x y acc).1.graph = acc.1.graph := by
  unfold relaxArc; dsimp only; split_ifs <;> rfl

theorem foldl_graph {β : Type*} (F : DS n × β → Fin n → DS n × β)
    (hF : ∀ a y, (F a y).1.graph = a.1.graph) :
    ∀ (l : List (Fin n)) (a : DS n × β), (l.foldl F a).1.graph = a.1.graph := by
  intro l
  induction l with
  | nil => intro a; rfl
  | cons y l ih => intro a; rw [List.foldl_cons, ih, hF]

theorem relaxLoop_graph (inc : Bool) (A : Finset (Fin n)) :
    ∀ (fuel : ℕ) (ds : DS n) (S : Finset (Fin n)) (c : ℕ) (P : Finset (Fin n))
      (E : Finset (Fin n × Fin n)), (relaxLoop inc A fuel ds S c P E).ds.graph = ds.graph := by
  intro fuel
  induction fuel with
  | zero => intro ds S c P E; rfl
  | succ fuel ih =>
    intro ds S c P E
    simp only [relaxLoop]
    split
    · rfl
    · rw [ih]
      rw [foldl_graph _ (fun a y => relaxArc_graph _ _ _ _)]

theorem initDS_graph (G : WDigraph n) (s : Fin n) : (initDS G s).ds.graph = G := by
  unfold initDS
  dsimp only
  rw [relaxLoop_graph]

theorem spt_isSPT (G : WDigraph n) (s : Fin n) : IsSPT G s (spt G s) :=
  (reachable_inv G s (initDS G s).ds ⟨G, [], rfl, initDS_graph G s⟩).2.2.1

/-! ## Lists given by functions -/

theorem walkWeight_ofFn (G : WDigraph n) :
    ∀ (k : ℕ) (f : Fin (k + 1) → Fin n),
      G.walkWeight (List.ofFn f) = ∑ i : Fin k, G.ewt (f i.castSucc) (f i.succ) := by
  intro k
  induction k with
  | zero => intro f; simp [WDigraph.walkWeight]
  | succ k ih =>
    intro f
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    have := ih (fun i => f i.succ)
    rw [List.ofFn_succ] at this
    change G.ewt (f 0) (f (Fin.succ 0)) + G.walkWeight _ = _
    rw [this]
    rfl

theorem isWalk_ofFn (G : WDigraph n) (k : ℕ) (f : Fin (k + 1) → Fin n) :
    G.IsWalk (List.ofFn f) ↔ ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ) := by
  unfold WDigraph.IsWalk
  rw [List.isChain_ofFn]
  constructor
  · rintro ⟨-, h⟩ i
    exact h i.1 (by omega)
  · intro h
    refine ⟨by simp, fun i hi => h ⟨i, by omega⟩⟩

theorem ofFn_get_eq (l : List (Fin n)) (k : ℕ) (hl : l.length = k + 1) :
    List.ofFn (fun i : Fin (k + 1) => l.get ⟨i, by omega⟩) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2; rw [List.getElem_ofFn]; rfl

/-- The tree path of a vertex whose ancestor chain reaches the source. -/
theorem tree_path {G : WDigraph n} {s : Fin n} {par : Fin n → Option (Fin n)}
    (hT : IsSPT G s par) (x : Fin n) (hx : ∃ k, anc par x k = some s) (k : ℕ)
    (hk : treeDepth par s x = k) :
    ∃ f : Fin (k + 1) → Fin n, Function.Injective f ∧ f 0 = s ∧ f (Fin.last k) = x ∧
      (∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) ∧
      ∑ i : Fin k, G.ewt (f i.castSucc) (f i.succ) = G.dist s x := by
  have hD : anc par x k = some s := hk ▸ S62.treeDepth_spec par s x hx
  have hmin : ∀ m < k, anc par x m ≠ some s := fun m hm =>
    S62.anc_ne_of_lt_treeDepth par s x (hk ▸ hm)
  obtain ⟨-, hw, hwt, -⟩ := QL.chain_facts G s par hT k x hD hmin
  obtain ⟨hnd, -⟩ := QL.ancList_nodup s par hT.src_none k x hD hmin
  have hlen := QL.ancList_length par s k x hD
  set l := (QL.ancList par x k).reverse with hl
  have hll : l.length = k + 1 := by rw [hl, List.length_reverse, hlen]
  have hlnd : l.Nodup := List.nodup_reverse.2 hnd
  set f : Fin (k + 1) → Fin n := fun i => l.get ⟨i, by omega⟩ with hf
  have hof : List.ofFn f = l := ofFn_get_eq l k hll
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← List.nodup_ofFn, hof]; exact hlnd
  · have h1 := hw.2.1
    rw [← hof, List.ofFn_succ, List.head?_cons] at h1
    exact Option.some.inj h1
  · have h1 := hw.2.2
    rw [← hof, List.getLast?_eq_getElem?] at h1
    simp only [List.length_ofFn, add_tsub_cancel_right, List.getElem?_ofFn] at h1
    simp at h1
    exact h1
  · rw [← isWalk_ofFn, hof]; exact hw.1
  · rw [← walkWeight_ofFn, hof, hwt]

theorem treeDepth_zero_of_not {par : Fin n → Option (Fin n)} {s x : Fin n}
    (h : ¬ ∃ k, anc par x k = some s) : treeDepth par s x = 0 :=
  S62.treeDepth_eq_zero_of_not par s x h

/-- Every vertex of a walk from `s` given by a function is reachable. -/
theorem reach_ofFn (G : WDigraph n) (s : Fin n) (k : ℕ) (f : Fin (k + 1) → Fin n)
    (h0 : f 0 = s) (hadj : ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) :
    ∀ i : Fin (k + 1), G.Reach s (f i) := by
  intro i
  induction i using Fin.induction with
  | zero => rw [h0]; exact ⟨[s], by simp [WDigraph.IsWalkFrom, WDigraph.IsWalk]⟩
  | succ i ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨_, (GWalk.isWalkFrom_append_single G (hadj i) l s hl).1⟩

end ExactDynamicSSSP.ExpectedUpdate.PK

namespace ExactDynamicSSSP.ExpectedUpdate.PK

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem hop_le_reach (s : Fin n) (g : Sample n) (x : Fin n) :
    hop s g x ≤ reachCount s g ∧ (hop s g x ≠ 0 → g.graph.Reach s x) := by
  classical
  have hT := spt_isSPT g.graph s
  unfold hop
  by_cases hx : ∃ k, anc (spt g.graph s) x k = some s
  · obtain ⟨f, hfi, hf0, hfl, hadj, -⟩ := tree_path hT x hx _ rfl
    have hr := reach_ofFn g.graph s _ f hf0 hadj
    refine ⟨?_, fun _ => hfl ▸ hr _⟩
    have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun y => g.graph.Reach s y) := by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
      obtain ⟨i, rfl⟩ := hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hr i
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin] at this
    unfold reachCount
    convert (Nat.le_succ _).trans this
  · rw [treeDepth_zero_of_not hx]
    exact ⟨Nat.zero_le _, fun h => absurd rfl h⟩

theorem sum_hop_le_sq (s : Fin n) (g : Sample n) :
    ∑ x, hop s g x ≤ reachCount s g ^ 2 := by
  classical
  have h1 : ∀ x, hop s g x ≤ if g.graph.Reach s x then reachCount s g else 0 := by
    intro x
    obtain ⟨h1, h2⟩ := hop_le_reach s g x
    split_ifs with h
    · exact h1
    · by_contra hc; exact h (h2 (by omega))
  calc ∑ x, hop s g x ≤ ∑ x, (if g.graph.Reach s x then reachCount s g else 0) :=
        Finset.sum_le_sum (fun x _ => h1 x)
    _ = (Finset.univ.filter fun x => g.graph.Reach s x).card * reachCount s g := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    _ = reachCount s g ^ 2 := by
        rw [sq]; congr 1

theorem totalHop_le_reach_sq' {n : ℕ} (C : ℝ) (s : Fin n) (j : ℕ) :
    totalHop n C s j ≤ ∫⁻ g, ((reachCount s g : ℝ≥0∞)) ^ 2 ∂(gnm n C j) := by
  unfold totalHop
  split_ifs
  · exact zero_le
  · apply lintegral_mono
    intro g
    have := sum_hop_le_sq s g
    show ((∑ x, hop s g x : ℕ) : ℝ≥0∞) ≤ (reachCount s g : ℝ≥0∞) ^ 2
    exact_mod_cast this

end ExactDynamicSSSP.ExpectedUpdate.PK

namespace ExactDynamicSSSP.ExpectedUpdate.PK

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

/-- `P_k(g)`: the number of simple `k`-arc paths from `s` present in `g`. -/
noncomputable def numPaths (s : Fin n) (k : ℕ) (g : Sample n) : ℕ :=
  (Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s ∧
        ∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ))).card

theorem numPaths_measurable (s : Fin n) (k : ℕ) :
    Measurable (fun g : Sample n => (numPaths s k g : ℝ≥0∞)) := by
  classical
  have : (fun g : Sample n => (numPaths s k g : ℝ≥0∞)) =
      (fun S : Finset (Fin n × Fin n) =>
        ((Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s ∧
          ∀ i : Fin k, (f i.castSucc, f i.succ) ∈ S ∧ f i.castSucc ≠ f i.succ)).card : ℝ≥0∞)) ∘
        Prod.fst := by
    funext g
    simp only [Function.comp, numPaths, graph_adj]
  rw [this]
  exact (measurable_of_countable _).comp measurable_fst

theorem card_hop_eq_le (s : Fin n) (g : Sample n) (k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter (fun x => hop s g x = k)).card ≤ numPaths s k g := by
  classical
  unfold numPaths
  refine le_trans (Finset.card_le_card
    (t := Finset.image (fun f : Fin (k + 1) → Fin n => f (Fin.last k)) _) ?_) Finset.card_image_le
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hT := spt_isSPT g.graph s
  unfold hop at hx
  have hc : ∃ m, anc (spt g.graph s) x m = some s := by
    by_contra hc
    rw [treeDepth_zero_of_not hc] at hx; omega
  obtain ⟨f, hfi, hf0, hfl, hadj, -⟩ := tree_path hT x hc k hx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨f, ⟨hfi, hf0, hadj⟩, hfl⟩

theorem sum_hop_le_paths (s : Fin n) (g : Sample n) :
    ∑ x, hop s g x ≤ ∑ k ∈ Finset.range (n + 1), numPaths s k g * k := by
  classical
  have hmap : ∀ x ∈ (Finset.univ : Finset (Fin n)), hop s g x ∈ Finset.range (n + 1) := by
    intro x _
    have h1 := (hop_le_reach s g x).1
    have h2 : reachCount s g ≤ n := by
      unfold reachCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    simp only [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.1 hx).2), Finset.sum_const,
    smul_eq_mul]
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · apply Nat.mul_le_mul_right
    have := card_hop_eq_le s g k h
    convert this using 2

theorem sum_k_geom_le (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 3 / 4) (M : ℕ) :
    ∑ k ∈ Finset.range M, (k : ℝ) * r ^ k ≤ 16 * r := by
  have hr1 : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; linarith
  have hs : Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by
    have := summable_pow_mul_geometric_of_norm_lt_one 1 hr1
    simpa using this
  calc ∑ k ∈ Finset.range M, (k : ℝ) * r ^ k ≤ ∑' k : ℕ, (k : ℝ) * r ^ k :=
        hs.sum_le_tsum _ (fun k _ => by positivity)
    _ = r / (1 - r) ^ 2 := tsum_coe_mul_geometric_of_norm_lt_one hr1
    _ ≤ 16 * r := by
        have h1 : 0 < (1 - r) ^ 2 := by nlinarith
        rw [div_le_iff₀ h1]
        have h2 : 1 / 16 ≤ (1 - r) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 hr0]

theorem subcritical_totalHop' {n : ℕ} (C : ℝ) (hC : 0 < C) (s : Fin n) (j : ℕ)
    (hj : 4 * j ≤ 3 * n) : totalHop n C s j ≤ ENNReal.ofReal (16 * (j : ℝ) / n) := by
  unfold totalHop
  split_ifs with hj0
  · exact zero_le
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact s.elim0)
  have hjN : j ≤ numPairs n := by
    unfold numPairs
    rcases Nat.lt_or_ge n 2 with h | h
    · omega
    · have : n ≤ n * (n - 1) := Nat.le_mul_of_pos_right n (by omega)
      omega
  calc ∫⁻ g, ((∑ x, hop s g x : ℕ) : ℝ≥0∞) ∂(gnm n C j)
      ≤ ∫⁻ g, ∑ k ∈ Finset.range (n + 1), (k : ℝ≥0∞) * (numPaths s k g : ℝ≥0∞) ∂(gnm n C j) := by
        apply lintegral_mono
        intro g
        have := sum_hop_le_paths s g
        calc ((∑ x, hop s g x : ℕ) : ℝ≥0∞)
            ≤ ((∑ k ∈ Finset.range (n + 1), numPaths s k g * k : ℕ) : ℝ≥0∞) := by
              exact_mod_cast this
          _ = _ := by
              push_cast
              apply Finset.sum_congr rfl; intro k _; ring
    _ = ∑ k ∈ Finset.range (n + 1), (k : ℝ≥0∞) * ∫⁻ g, (numPaths s k g : ℝ≥0∞) ∂(gnm n C j) := by
        rw [lintegral_finsetSum _ (fun k _ => (numPaths_measurable s k).const_mul _)]
        apply Finset.sum_congr rfl
        intro k _
        rw [lintegral_const_mul _ (numPaths_measurable s k)]
    _ ≤ ∑ k ∈ Finset.range (n + 1), (k : ℝ≥0∞) * ENNReal.ofReal (((j : ℝ) / n) ^ k) := by
        apply Finset.sum_le_sum
        intro k _
        gcongr
        exact simple_paths_first_moment' C hC s j k hjN
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((j : ℝ) / n) ^ k) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
        apply Finset.sum_congr rfl
        intro k _
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (16 * (j : ℝ) / n) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_div_assoc]
        apply sum_k_geom_le _ (by positivity)
        rw [div_le_iff₀ (by exact_mod_cast hn)]
        have : (4 * j : ℝ) ≤ 3 * n := by exact_mod_cast hj
        linarith

end ExactDynamicSSSP.ExpectedUpdate.PK

theorem solution {n : ℕ} (C : ℝ) (hC : 0 < C) (s : Fin n) (j : ℕ)
    (hj : 4 * j ≤ 3 * n) : ExactDynamicSSSP.ExpectedUpdate.totalHop n C s j ≤
      ENNReal.ofReal (16 * (j : ℝ) / n) :=
  ExactDynamicSSSP.ExpectedUpdate.PK.subcritical_totalHop' C hC s j hj

