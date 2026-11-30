-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.sample_success
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:17:30.375375+00:00
-- url     : https://prove2.me/submissions/ce633c89-c5cf-432a-b3f4-f95d306b1d0b

import Theorems.hex_4e.hex_cf.Thm_SpatialHalfspace_FullLabels_count_hoeffding
import Definitions.hex_ed.hex_02.Def_SpatialHalfspace_FullLabels_Construction

open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal

namespace GKSAux
open SpatialHalfspace.FullLabels
variable {D : ℕ}

lemma zpt_apply (e : Fin (D / 2)) (i : Bool) (k : Fin D) :
    (zpt e i) k = if k.val = 2 * e.val + i.toNat then 1 else 0 := by
  unfold zpt
  rw [PiLp.single_apply]
  congr 1
  simp [Fin.ext_iff]

lemma pp_apply (e : Fin (D / 2)) (j : Fin 3) (k : Fin D) :
    (pairPoint e j) k =
      (if j = 0 then (1/2 : ℝ) else if j = 1 then 1 else 0) * (if k.val = 2 * e.val then 1 else 0) +
      (if j = 0 then (1/2 : ℝ) else if j = 1 then 0 else 1) * (if k.val = 2 * e.val + 1 then 1 else 0) := by
  fin_cases j <;> simp [pairPoint, mid, midpoint2, zpt_apply]

lemma two_e_lt (e : Fin (D / 2)) : 2 * e.val + 1 < D := by have := e.isLt; omega

lemma pp_eq_iff (e e' : Fin (D / 2)) (j k : Fin 3) :
    pairPoint e' k = pairPoint e j ↔ e' = e ∧ k = j := by
  constructor
  · intro h
    have hc : ∀ c : Fin D, (pairPoint e' k) c = (pairPoint e j) c := fun c => by rw [h]
    have h1 := hc ⟨2 * e.val, by have := two_e_lt e; omega⟩
    have h2 := hc ⟨2 * e.val + 1, two_e_lt e⟩
    have h3 := hc ⟨2 * e'.val, by have := two_e_lt e'; omega⟩
    have h4 := hc ⟨2 * e'.val + 1, two_e_lt e'⟩
    simp only [pp_apply] at h1 h2 h3 h4
    by_cases hee : e' = e
    · subst hee
      refine ⟨rfl, ?_⟩
      fin_cases j <;> fin_cases k <;> simp at h1 h2 h3 h4 ⊢
    · exfalso
      have hv : e'.val ≠ e.val := fun hv => hee (Fin.ext hv)
      have a1 : ¬ (2 * e.val = 2 * e'.val) := by omega
      have a2 : ¬ (2 * e.val = 2 * e'.val + 1) := by omega
      have a3 : ¬ (2 * e.val + 1 = 2 * e'.val) := by omega
      have a4 : ¬ (2 * e.val + 1 = 2 * e'.val + 1) := by omega
      have a5 : ¬ (2 * e'.val = 2 * e.val) := by omega
      have a6 : ¬ (2 * e'.val = 2 * e.val + 1) := by omega
      have a7 : ¬ (2 * e'.val + 1 = 2 * e.val) := by omega
      have a8 : ¬ (2 * e'.val + 1 = 2 * e.val + 1) := by omega
      fin_cases j <;> fin_cases k <;> simp [a1, a2, a3] at h1 h2 h3 h4
  · rintro ⟨rfl, rfl⟩; rfl

lemma pp_ne_zero (e : Fin (D / 2)) (j : Fin 3) : pairPoint e j ≠ 0 := by
  intro h
  have h1 : (pairPoint e j) ⟨2 * e.val, by have := two_e_lt e; omega⟩ = (0 : Vec D) ⟨2 * e.val, by have := two_e_lt e; omega⟩ := by rw [h]
  have h2 : (pairPoint e j) ⟨2 * e.val + 1, two_e_lt e⟩ = (0 : Vec D) ⟨2 * e.val + 1, two_e_lt e⟩ := by rw [h]
  simp only [pp_apply] at h1 h2
  fin_cases j <;> simp at h1 h2



lemma muD_pp (u : Term D) (j : Fin 3) :
    muD D u {pairPoint u.1 j} = ENNReal.ofReal (![alpha, rho, rho] j) := by
  have h0 : (0 : Vec D) ∉ ({pairPoint u.1 j} : Set (Vec D)) := by
    simp only [Set.mem_singleton_iff]; exact fun h => pp_ne_zero u.1 j h.symm
  have hk : ∀ k : Fin 3, (Measure.dirac (pairPoint u.1 k) : Measure (Vec D)) {pairPoint u.1 j} =
      if k = j then 1 else 0 := by
    intro k
    rw [Measure.dirac_apply, Set.indicator]
    simp only [Set.mem_singleton_iff, pp_eq_iff, true_and, Pi.one_apply]
  have hm : mid u.1 = pairPoint u.1 0 := rfl
  have hz0 : zpt u.1 false = pairPoint u.1 1 := rfl
  have hz1 : zpt u.1 true = pairPoint u.1 2 := rfl
  unfold muD
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply, Set.indicator_of_notMem h0, hm, hz0, hz1, hk, hk, hk]
  fin_cases j <;> simp

lemma mass_ge (j : Fin 3) : (1 / 64 : ℝ) ≤ ![alpha, rho, rho] j := by
  fin_cases j <;> simp [alpha, rho]

end GKSAux

open SpatialHalfspace.FullLabels GKSAux in
open Classical in
theorem solution (D : ℕ) (hD : 2 ≤ D) (ε δ : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℕ) (hN : 512 * Real.log (6 * D / δ) / ε ^ 2 ≤ N)
    (Pt : Term D → Measure (Example D)) (hPt : Pt ∈ env (muD D)) :
    ENNReal.ofReal (1 - δ) ≤ sampleModel Pt {x | ∀ u : Term D, ∀ j : Fin 3,
      |(((Finset.range N).filter fun i => x u i = (pairPoint u.1 j, true)).card : ℝ) / N /
          (![alpha, rho, rho] j) - condProbOne (Pt u) (pairPoint u.1 j)| ≤ 2 * ε} := by
  have hD0 : (0 : ℝ) < D := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hlogpos : 0 < Real.log (6 * D / δ) := by
    apply Real.log_pos
    have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
    rw [lt_div_iff₀ hδ0]; linarith
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
    exact_mod_cast this
  have : ∀ u, IsProbabilityMeasure (Pt u) := fun u => (hPt u).1
  have hI : ∀ u, IsProbabilityMeasure (iidStream (Pt u)) := fun u => by
    unfold iidStream; infer_instance
  set μ := sampleModel Pt with hμ
  -- bad events
  let Bad : Term D → Fin 3 → Set (SampleInp D) := fun u j =>
    {s | 2 * ε < |(((Finset.range N).filter fun i => s i = (pairPoint u.1 j, true)).card : ℝ) / N /
          (![alpha, rho, rho] j) - condProbOne (Pt u) (pairPoint u.1 j)|}
  have hbad : ∀ u j, iidStream (Pt u) (Bad u j) ≤ ENNReal.ofReal (δ / (3 * D)) := by
    intro u j
    have hm : 0 < ![alpha, rho, rho] j := lt_of_lt_of_le (by norm_num) (mass_ge j)
    have hmx : Pt u ({pairPoint u.1 j} ×ˢ Set.univ) = ENNReal.ofReal (![alpha, rho, rho] j) := by
      rw [← muD_pp u j, ← (hPt u).2, Measure.map_apply measurable_fst (measurableSet_singleton _),
        Set.prod_univ]
    refine (count_hoeffding (Pt u) (pairPoint u.1 j) _ hm hmx N hNpos (2 * ε) (by positivity)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hexp : Real.exp (-2 * N * (2 * ε * ![alpha, rho, rho] j) ^ 2) ≤ δ / (6 * D) := by
      have h1 : -2 * (N : ℝ) * (2 * ε * ![alpha, rho, rho] j) ^ 2 ≤ -Real.log (6 * D / δ) := by
        have hmg := mass_ge j
        have hsq : (2 * ε * (1 / 64)) ^ 2 ≤ (2 * ε * ![alpha, rho, rho] j) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity); nlinarith
        have hN' : Real.log (6 * D / δ) ≤ N * ε ^ 2 / 512 := by
          rw [div_le_iff₀ (by positivity)] at hN
          rw [le_div_iff₀ (by norm_num)]; nlinarith
        have hNn : (0 : ℝ) ≤ N := by positivity
        nlinarith
      calc Real.exp (-2 * N * (2 * ε * ![alpha, rho, rho] j) ^ 2) ≤ Real.exp (-Real.log (6 * D / δ)) :=
            Real.exp_le_exp.2 h1
        _ = δ / (6 * D) := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    have : 2 * (δ / (6 * D)) = δ / (3 * D) := by field_simp; ring
    linarith
  have hcompl : {x : Term D → SampleInp D | ∀ u : Term D, ∀ j : Fin 3,
      |(((Finset.range N).filter fun i => x u i = (pairPoint u.1 j, true)).card : ℝ) / N /
          (![alpha, rho, rho] j) - condProbOne (Pt u) (pairPoint u.1 j)| ≤ 2 * ε}ᶜ ⊆
      ⋃ u, ⋃ j, (fun x : Term D → SampleInp D => x u) ⁻¹' Bad u j := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨u, j, h⟩ := hx
    exact Set.mem_iUnion.2 ⟨u, Set.mem_iUnion.2 ⟨j, h⟩⟩
  have hmp : ∀ u, MeasurePreserving (fun x : Term D → SampleInp D => x u) μ (iidStream (Pt u)) :=
    fun u => measurePreserving_eval_infinitePi (fun u => iidStream (Pt u)) u
  have hsum : μ (⋃ u, ⋃ j, (fun x : Term D → SampleInp D => x u) ⁻¹' Bad u j) ≤ ENNReal.ofReal δ := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun u _ => measure_iUnion_fintype_le _ _).trans ?_
    calc ∑ u : Term D, ∑ j : Fin 3, μ ((fun x : Term D → SampleInp D => x u) ⁻¹' Bad u j)
        ≤ ∑ u : Term D, ∑ j : Fin 3, ENNReal.ofReal (δ / (3 * D)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun j _ =>
            ((hmp u).measure_preimage_le _).trans (hbad u j)
      _ = ENNReal.ofReal ((Fintype.card (Term D) * 3 : ℕ) * (δ / (3 * D))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]; push_cast; ring
      _ ≤ ENNReal.ofReal δ := by
          apply ENNReal.ofReal_le_ofReal
          have hc : ((Fintype.card (Term D) * 3 : ℕ) : ℝ) ≤ 3 * D := by
            have : Fintype.card (Term D) * 3 ≤ 3 * D := by
              simp [Fintype.card_prod]; omega
            exact_mod_cast this
          calc ((Fintype.card (Term D) * 3 : ℕ) : ℝ) * (δ / (3 * D)) ≤ (3 * D) * (δ / (3 * D)) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = δ := by field_simp
  set G := {x : Term D → SampleInp D | ∀ u : Term D, ∀ j : Fin 3,
      |(((Finset.range N).filter fun i => x u i = (pairPoint u.1 j, true)).card : ℝ) / N /
          (![alpha, rho, rho] j) - condProbOne (Pt u) (pairPoint u.1 j)| ≤ 2 * ε}
  have : IsProbabilityMeasure μ := by rw [hμ]; unfold sampleModel; dsimp only; infer_instance
  have h1 : (1 : ℝ≥0∞) ≤ μ G + ENNReal.ofReal δ := by
    calc (1 : ℝ≥0∞) = μ (G ∪ Gᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ μ G + μ Gᶜ := measure_union_le _ _
      _ ≤ μ G + ENNReal.ofReal δ := add_le_add le_rfl ((measure_mono hcompl).trans hsum)
  rw [ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
  exact tsub_le_iff_right.2 h1
