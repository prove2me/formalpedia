-- Prove2me | Definitions.hex_43.hex_d1.Def_PropK4Split06
-- name    : PropK4Split06
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:01:39.239918+00:00
-- url     : https://prove2.me/theorems/43d19814-6d1f-5128-a7a6-64b4ea0fff0c
-- title:
--   Propeller K4 split chunk 06
-- statement:
--   Chunk 06 of PropK4 split definition chain after PropK4Split05. Predecessor PropK4Split05 job 31e53913 PUBLISHED theorem 5add42cb-b2f5-51ca-b2ef-efa1bcdc3765 this run (harvest-run100-job-31e53913.json asserted; posted run99 PENDING); manifest chunk6 sha==gate FULL64 build exit 0; L1 import Mathlib, L4 import Definitions.Def_PropK4Split05; 0 bans incl comments; stripped name PropK4Split06.
-- source:
--   Local v4.33.1 port; see prop-case_k4_strict-split2/chunk06/Def_PropK4Split06.lean (gate run100).

import Mathlib
import Definitions.hex_46.hex_44.Def_GaussianPropeller
import Definitions.hex_0a.hex_25.Def_OAI_Probability_GaussianPropeller_Dual
import Definitions.hex_5a.hex_dd.Def_PropK4Split05

open MeasureTheory ProbabilityTheory OAI.GaussianPropeller
open OAI.GaussianPropeller.Reduction
open scoped RealInnerProductSpace ENNReal

namespace PropK4Aux

theorem aux_hz_ne {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (i : Fin 4) : centroid (A i) ≠ 0 := by
  classical
  intro hzi
  have hle : ∀ j, ∀ᵐ x ∂gaussian 3, x ∈ A i → ⟪centroid (A j), x⟫ ≤ 0 := by
    intro j
    filter_upwards [hcrit i] with x hx hxA
    have hx2 : x ∈ closedCell (fun j => centroid (A j)) i := hx.mp hxA
    have h1 := hx2 j
    simp only [] at h1
    rw [hzi, inner_zero_left] at h1
    exact h1
  have hzero : ∀ j, ∀ᵐ x ∂gaussian 3, x ∈ A i → ⟪centroid (A j), x⟫ = 0 := by
    intro j
    have hi : Integrable (fun x => -⟪centroid (A j), x⟫) ((gaussian 3).restrict (A i)) :=
      (((integrable_id_gaussian 3).const_inner _).neg).restrict
    have hnonneg : (fun _ => (0:ℝ)) ≤ᵐ[(gaussian 3).restrict (A i)] (fun x => -⟪centroid (A j), x⟫) := by
      have h2 : ∀ᵐ x ∂(gaussian 3).restrict (A i), (fun _ => (0:ℝ)) x ≤ -⟪centroid (A j), x⟫ := by
        rw [ae_restrict_iff' (hA.1 i)]
        filter_upwards [hle j] with x hx hxA
        have hx2 := hx hxA; show (0:ℝ) ≤ -⟪centroid (A j), x⟫; linarith
      exact h2
    have hint : ∫ x, -⟪centroid (A j), x⟫ ∂((gaussian 3).restrict (A i)) = 0 := by
      rw [integral_neg, integral_inner (integrable_id_restrict 3 (A i))]
      change -⟪centroid (A j), centroid (A i)⟫ = 0
      rw [hzi, inner_zero_right, neg_zero]
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp hint
    have hz2 : ∀ᵐ x ∂gaussian 3, x ∈ A i → -⟪centroid (A j), x⟫ = 0 := by
      have h3 : ∀ᵐ x ∂(gaussian 3).restrict (A i), -⟪centroid (A j), x⟫ = (0 : Space 3 → ℝ) x := hz
      rw [ae_restrict_iff' (hA.1 i)] at h3
      filter_upwards [h3] with x hx hxA
      have hx2 := hx hxA; simpa using hx2
    filter_upwards [hz2] with x hx hxA
    have hx2 := hx hxA; linarith
  -- pick j0 with z j0 ≠ 0 (exists: span dim 3 > 0, so some centroid nonzero; in fact at least... take any nonzero)
  have hex : ∃ j, centroid (A j) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have : Submodule.span ℝ (Set.range fun j => centroid (A j)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨j, rfl⟩
      simp only [Submodule.mem_bot]
      exact hcon j
    rw [this] at hspan; simp at hspan
  obtain ⟨j0, hj0⟩ := hex
  have hnull : gaussian 3 {x | ⟪centroid (A j0), x⟫ = 0} = 0 :=
    gaussian_hyperplane_null _ hj0 0
  -- A i ⊆ {⟪z j0,·⟫=0} ∪ bad null set
  have hsub : ∀ᵐ x ∂gaussian 3, x ∈ A i → x ∈ {x | ⟪centroid (A j0), x⟫ = 0} := by
    filter_upwards [hzero j0] with x hx hxA; exact hx hxA
  have hmea : gaussian 3 (A i) ≤ gaussian 3 {x | ⟪centroid (A j0), x⟫ = 0} :=
    measure_mono_ae hsub
  rw [hnull] at hmea
  exact absurd hmea (not_le.mpr (hpos i))

theorem aux_exists_span_cone {z : Fin 4 → Space 3} (hsum : ∑ j, z j = 0)
    (i : Fin 4) (hzi : z i ≠ 0)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range z)) = 3)
    (hcen : centroid (closedCell z i) = z i) :
    ∃ K : Set (Space 3), MeasurableSet K ∧
      (∀ r : ℝ, 0 < r → ∀ x, r • x ∈ K ↔ x ∈ K) ∧
      (gaussian 3).real K = (gaussian 3).real (closedCell z i) ∧
      (∫ x, K.indicator (fun x : Space 3 => x 0) x ∂gaussian 3) = ‖z i‖ := by
  classical
  let V := Submodule.span ℝ (Set.range z)
  let zv : Fin 4 → V := fun j => ⟨z j, Submodule.subset_span (Set.mem_range_self j)⟩
  have hnorm : 0 < ‖z i‖ := norm_pos_iff.mpr hzi
  let e : V := ‖z i‖⁻¹ • zv i
  have he : ‖e‖ = 1 := by simp [e, zv, norm_smul, hnorm.ne']
  obtain ⟨b, hb⟩ := OAI.GaussianPropeller.Coords.exists_basis_zero hdim e he
  let T : Space 3 → Space 3 := fun x => b.repr (V.orthogonalProjectionOnto x)
  let w : Fin 4 → Space 3 := fun j => b.repr (zv j)
  let K := closedCell w i
  have hT : Continuous T := b.repr.continuous.comp V.orthogonalProjectionOnto.continuous
  have hm : (gaussian 3).map T = gaussian 3 := coordinates_law b
  have hs : ∀ j x, ⟪w j, T x⟫ = ⟪z j, x⟫ := by
    intro j x
    dsimp [w, T]
    rw [b.repr.inner_map_map, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hp : T ⁻¹' K = closedCell z i := by
    ext x
    simp only [K, closedCell, Set.mem_preimage, Set.mem_setOf_eq, hs]
  refine ⟨K, measurableSet_closedCell w i, closedCell_cone w i, ?_, ?_⟩
  · have h2 : (gaussian 3).real K = ((gaussian 3).map T).real K := by rw [hm]
    rw [h2, measureReal_def, Measure.map_apply hT.measurable (measurableSet_closedCell w i), hp, measureReal_def]
  have ht0 : ∀ x, T x 0 = ‖z i‖⁻¹ * ⟪z i, x⟫ := by
    intro x
    dsimp [T]
    rw [b.repr_apply_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hb]
    simp only [e, Submodule.coe_smul, zv, real_inner_smul_left]
  have hi := integral_map (μ := gaussian 3) (φ := T)
    (f := K.indicator (fun x : Space 3 => x 0)) hT.aemeasurable
    (((by fun_prop : Continuous (fun x : Space 3 => x 0)).stronglyMeasurable.indicator
      (measurableSet_closedCell w i)).aestronglyMeasurable)
  rw [hm] at hi
  rw [hi]
  have heq : (fun x => K.indicator (fun x : Space 3 => x 0) (T x)) =
      (closedCell z i).indicator (fun x => ‖z i‖⁻¹ * ⟪z i, x⟫) := by
    funext x
    have hh : T x ∈ K ↔ x ∈ closedCell z i := Set.ext_iff.mp hp x
    by_cases hx : x ∈ closedCell z i
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (hh.mpr hx), ht0]
    · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hh.mp hx)]
  rw [heq, integral_indicator (measurableSet_closedCell z i), integral_const_mul]
  have hinner : (∫ x in closedCell z i, ⟪z i, x⟫ ∂gaussian 3) =
      ⟪z i, centroid (closedCell z i)⟫ := Pair.integral_inner_eq_inner_integral _ _
  rw [hinner]
  change ‖z i‖⁻¹ * ⟪z i, centroid (closedCell z i)⟫ = ‖z i‖
  rw [hcen, real_inner_self_eq_norm_sq]
  field_simp

theorem aux_cap3 {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hC : 9 / (8 * Real.pi) < value A) (i : Fin 4) :
    ‖centroid (A i)‖ / Real.sqrt (value A) ≤
      (8 / 3 : ℝ) * (gaussian 3).real (A i) * (1 - (gaussian 3).real (A i)) := by
  classical
  have hCp : 0 < value A := (by positivity : (0:ℝ) < 9 / (8 * Real.pi)).trans hC
  have hz : centroid (A i) ≠ 0 := aux_hz_ne hA hpos hcrit hspan i
  have hcen : centroid (closedCell (fun j => centroid (A j)) i) = centroid (A i) :=
    centroid_congr_ae (hcrit i).symm
  obtain ⟨K, hK, hcone, hP, hM⟩ := aux_exists_span_cone (sum_centroid_eq_zero hA) i hz hspan hcen
  -- probability bounds for A i
  have hp1 : 0 < (gaussian 3).real (A i) := by
    have : IsProbabilityMeasure (gaussian 3) := inferInstanceAs (IsProbabilityMeasure (stdGaussian (Space 3)))
    exact ENNReal.toReal_pos (ne_of_gt (hpos i)) (measure_ne_top _ _)
  have hp2 : (gaussian 3).real (A i) ≤ 1 / 2 := by
    -- on closedCell i, ⟪z i,x⟫ ≥ 0 (winning), so closedCell i ⊆ {⟪-e,x⟫ ≤ 0} halfspace, measure 1/2
    have hsum : ∑ j, centroid (A j) = 0 := sum_centroid_eq_zero hA
    let e : Space 3 := -(‖centroid (A i)‖⁻¹ • centroid (A i))
    have he : ‖e‖ = 1 := by simp [e, norm_smul, norm_ne_zero_iff.mpr hz]
    have hmap := OneCell.map_unit_inner_gaussian e he
    have hs : closedCell (fun j => centroid (A j)) i ⊆ {x | ⟪e, x⟫ ≤ 0} := by
      intro x hx
      have hn := winning_inner_nonneg (fun j => centroid (A j)) hsum i hx
      simp only [Set.mem_setOf_eq, e, inner_neg_left, real_inner_smul_left]
      exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hn)
    have heq : (gaussian 3) {x | ⟪e, x⟫ ≤ 0} = (gaussianReal 0 1) (Set.Iic 0) := by
      rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Iic]
      rfl
    have hh : gaussian 3 (closedCell (fun j => centroid (A j)) i) ≤ gaussian 3 {x | ⟪e, x⟫ ≤ 0} := measure_mono hs
    rw [← measure_congr (hcrit i), heq] at hh
    have hh' := ENNReal.toReal_mono (measure_ne_top _ _) hh
    change (gaussian 3).real (A i) ≤ (gaussianReal 0 1).real (Set.Iic 0) at hh'
    rw [← Quantile.Φ_eq_gaussianReal, Quantile.Φ_zero] at hh'
    exact hh'
  have hPA0 : (gaussian 3).real (A i) = (gaussian 3).real (closedCell (fun j => centroid (A j)) i) := by
    rw [measureReal_def, measureReal_def, measure_congr (hcrit i)]
  have hb := Cap.cone_three K hK hcone (by
      change (gaussian 3).real K ∈ Set.Ioo (0:ℝ) 1; rw [hP, ← hPA0]; exact ⟨hp1, by linarith⟩)
    (by change (gaussian 3).real K ≤ 1 / 2; rw [hP, ← hPA0]; exact hp2)
  change (∫ x, K.indicator (fun x : Space 3 => x 0) x ∂gaussian 3) ≤
    4 * OneCell.gaussianConst * (gaussian 3).real K * (1 - (gaussian 3).real K) at hb
  rw [hP, hM] at hb
  have hPA := hPA0
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hCp)).mpr
  have hs := sqrt_threshold hC
  have hh := mul_le_mul_of_nonneg_right
    (show 4 * OneCell.gaussianConst ≤ (8 / 3 : ℝ) * Real.sqrt (value A) by linarith only [hs])
    (show 0 ≤ (gaussian 3).real (A i) * (1 - (gaussian 3).real (A i)) by
      exact mul_nonneg hp1.le (by linarith only [hp2]))
  rw [← hPA] at hb
  nlinarith only [hb, hh]

theorem aux_optimal_of_ge {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hge : 9 / (8 * Real.pi) ≤ value A) : Optimal A := by
  refine ⟨hA, ?_⟩
  intro B hB
  exact (all_partition_bound 3 (by norm_num) 4 B hB).trans hge

theorem aux_pairwise_le {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hge : 9 / (8 * Real.pi) ≤ value A) :
    ∀ i j : Fin 4, i ≠ j → ⟪centroid (A i), centroid (A j)⟫ ≤ 0 := by
  intro i j hij
  have hbound := (aux_optimal_of_ge hA hge).2 (merge A i j) (merge_partition hA hij)
  rw [value_merge hA hij] at hbound
  linarith

theorem aux_pairwise_lt {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hC : 9 / (8 * Real.pi) < value A) :
    Pairwise (fun i j => ⟪centroid (A i), centroid (A j)⟫ < 0) := by
  intro i j hij
  have hle := aux_pairwise_le hA hC.le i j hij
  apply lt_of_le_of_ne hle
  intro heq
  -- ⟪z i, z j⟫ = 0; merging gives 3-cell partition with same value > thresh, contradicting three_partition_bound after dropping null cell
  have hval : value (merge A i j) = value A := by
    rw [value_merge hA hij, heq]; simp
  have hpart := merge_partition hA hij
  have hnull : gaussian 3 (merge A i j j) = 0 := by simp [merge, hij.symm]
  -- remove j-th null cell: Fin 3 partition via succAbove
  have hrm := remove_null_partition hpart j hnull
  have hvalrm := remove_null_value j hnull
  rw [hval] at hvalrm
  have hle3 := three_partition_bound (d := 3) (A := fun t : Fin 3 => merge A i j (j.succAbove t)) hrm
  rw [hvalrm] at hle3
  exact absurd hle3 (not_le.mpr hC)

theorem aux_prob_le_half {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (i : Fin 4) : (gaussian 3).real (A i) ≤ 1 / 2 := by
  classical
  have hz : centroid (A i) ≠ 0 := aux_hz_ne hA hpos hcrit hspan i
  have hsum : ∑ j, centroid (A j) = 0 := sum_centroid_eq_zero hA
  let e : Space 3 := -(‖centroid (A i)‖⁻¹ • centroid (A i))
  have he : ‖e‖ = 1 := by simp [e, norm_smul, norm_ne_zero_iff.mpr hz]
  have hmap := OneCell.map_unit_inner_gaussian e he
  have hs : closedCell (fun j => centroid (A j)) i ⊆ {x | ⟪e, x⟫ ≤ 0} := by
    intro x hx
    have hn := winning_inner_nonneg (fun j => centroid (A j)) hsum i hx
    simp only [Set.mem_setOf_eq, e, inner_neg_left, real_inner_smul_left]
    exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hn)
  have heq : (gaussian 3) {x | ⟪e, x⟫ ≤ 0} = (gaussianReal 0 1) (Set.Iic 0) := by
    rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Iic]
    rfl
  have hh : gaussian 3 (closedCell (fun j => centroid (A j)) i) ≤ gaussian 3 {x | ⟪e, x⟫ ≤ 0} :=
    measure_mono hs
  rw [← measure_congr (hcrit i), heq] at hh
  have hh' := ENNReal.toReal_mono (measure_ne_top _ _) hh
  change (gaussian 3).real (A i) ≤ (gaussianReal 0 1).real (Set.Iic 0) at hh'
  rw [← Quantile.Φ_eq_gaussianReal, Quantile.Φ_zero] at hh'
  exact hh'

theorem aux_prob_pos {A : Fin 4 → Set (Space 3)}
    (hpos : ∀ i, 0 < gaussian 3 (A i)) (i : Fin 4) :
    0 < (gaussian 3).real (A i) := by
  have : IsProbabilityMeasure (gaussian 3) :=
    inferInstanceAs (IsProbabilityMeasure (stdGaussian (Space 3)))
  exact ENNReal.toReal_pos (ne_of_gt (hpos i)) (measure_ne_top _ _)

theorem aux_loss_upper {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hC : 9 / (8 * Real.pi) < value A) (i : Fin 4) :
    (∫ x, max (⟪centroid (A i), x⟫ -
      omittedMax (by norm_num : 2 ≤ 4) (fun j => centroid (A j)) i x) 0 ∂gaussian 3) ≤
      ((4:ℝ)/((4:ℝ)-1)) * Quantile.φ (Quantile.q ((gaussian 3).real (A i))) *
      (Quantile.q ((gaussian 3).real (A i)) * (gaussian 3).real (A i) +
        Quantile.φ (Quantile.q ((gaussian 3).real (A i)))) := by
  classical
  let : IsProbabilityMeasure (gaussian 3) := inferInstanceAs (IsProbabilityMeasure (stdGaussian (Space 3)))
  have hCp : 0 < value A := (by positivity : (0:ℝ) < 9 / (8 * Real.pi)).trans hC
  let z : Fin 4 → Space 3 := fun j => centroid (A j)
  let v : {j : Fin 4 // j ≠ i} → Space 3 := fun j => z i - z j
  have hne : Nonempty {j : Fin 4 // j ≠ i} := by
    obtain ⟨j, hj⟩ := erase_univ_nonempty (by norm_num : 2 ≤ 4) i
    exact ⟨j, Finset.ne_of_mem_erase hj⟩
  have hneg := aux_pairwise_lt hA hpos hcrit hspan hC
  have hz : ∑ j, z j = 0 := sum_centroid_eq_zero hA
  obtain ⟨h, _, hh, hpair⟩ := Gram.exists_translation z hneg hz i
  simp only [Fintype.card_fin] at hpair
  have hcone : EhrhardCone.cone v = closedCell z i := difference_cone_eq z i
  have hae : A i =ᵐ[gaussian 3] EhrhardCone.cone v := by
    rw [hcone]; exact hcrit i
  have hcentroid : (∫ x in EhrhardCone.cone v, x ∂gaussian 3) = z i :=
    setIntegral_congr_set hae.symm
  have hp : EhrhardCone.prob v 0 = (gaussian 3).real (A i) := by
    rw [EhrhardCone.prob_zero]
    exact congrArg ENNReal.toReal (measure_congr hae.symm)
  have he (j : {j : Fin 4 // j ≠ i}) : 0 < ⟪v j, z i⟫ := by
    dsimp [v]
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hn := hneg j.property
    nlinarith only [hn, sq_nonneg ‖z i‖]
  have hβ : 0 < ⟪h, ∫ x in EhrhardCone.cone v, x ∂stdGaussian (Space 3)⟫ := by
    change 0 < ⟪h, ∫ x in EhrhardCone.cone v, x ∂gaussian 3⟫
    rw [hcentroid, hpair]
    norm_num
  have hup := EhrhardCone.integral_prob_upper v (z i) he h hβ
  change (∫ u in Set.Ioi (0:ℝ), EhrhardCone.prob v (-u • h)) ≤ _ at hup
  change _ ≤ Quantile.φ (Quantile.q (EhrhardCone.prob v 0)) *
    (Quantile.q (EhrhardCone.prob v 0) * EhrhardCone.prob v 0 +
      Quantile.φ (Quantile.q (EhrhardCone.prob v 0))) /
      ⟪h, ∫ x in EhrhardCone.cone v, x ∂gaussian 3⟫ at hup
  rw [hp, hcentroid, hpair] at hup
  have hfi : Integrable (fun x => max (⟪z i, x⟫ - omittedMax (by norm_num : 2 ≤ 4) z i x) 0) (gaussian 3) :=
    ((Integrable.const_inner _ (integrable_id_gaussian 3)).sub
      (omittedMax_integrable (by norm_num : 2 ≤ 4) z hz i)).sup (integrable_const 0)
  rw [hfi.integral_eq_integral_meas_le (ae_of_all _ (fun x => le_max_right _ _))]
  have heq : (∫ u in Set.Ioi (0:ℝ), (gaussian 3).real {x | u ≤ max (⟪z i, x⟫ - omittedMax (by norm_num : 2 ≤ 4) z i x) 0}) =
      ∫ u in Set.Ioi (0:ℝ), EhrhardCone.prob v (-u • h) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change (gaussian 3).real {x | u ≤ max (⟪z i, x⟫ - omittedMax (by norm_num : 2 ≤ 4) z i x) 0} = _
    rw [gap_event_eq (by norm_num : 2 ≤ 4) z i h hh hu]
    rfl
  change (∫ u in Set.Ioi (0:ℝ), (gaussian 3).real {x | u ≤ max (⟪z i, x⟫ - omittedMax (by norm_num : 2 ≤ 4) z i x) 0}) ≤ _
  rw [heq]
  convert hup using 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem aux_loss_constraint {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hC : 9 / (8 * Real.pi) < value A) (i : Fin 4) :
    ∃ x ≥ (0:ℝ), ProbabilityBounds.p x = (gaussian 3).real (A i) ∧
      (9 / (8 * Real.pi)) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 /
        (1 + Real.sqrt (1 - (4 / 3 : ℝ) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2)) ≤
        ProbabilityBounds.loss x := by
  classical
  have hCp : 0 < value A := (by positivity : (0:ℝ) < 9 / (8 * Real.pi)).trans hC
  have hP1 := aux_prob_pos hpos i
  have hP2 := aux_prob_le_half hA hpos hcrit hspan i
  obtain ⟨x, hx, hpx⟩ := ProbabilityBounds.exists_p hP1 hP2
  refine ⟨x, hx, hpx, ?_⟩
  have hopt : Optimal A := aux_optimal_of_ge hA hC.le
  have hl := (optimal_loss_lower (by norm_num : 2 ≤ 4) hopt i).trans
    (aux_loss_upper hA hpos hcrit hspan hC i)
  -- hl : value - sqrt(value)*sqrt(value - (4/3)*‖z‖^2) ≤ (4/3) * φ(q P)*(q P * P + φ(q P))
  have hlq : Quantile.φ (Quantile.q ((gaussian 3).real (A i))) *
      (Quantile.q ((gaussian 3).real (A i)) * (gaussian 3).real (A i) +
        Quantile.φ (Quantile.q ((gaussian 3).real (A i)))) = ProbabilityBounds.loss x :=
    (loss_eq_quantile ⟨hP1, by linarith⟩ hpx).symm
  have hl2 : (4:ℝ) / ((4:ℝ) - 1) * (Quantile.φ (Quantile.q ((gaussian 3).real (A i))) *
      (Quantile.q ((gaussian 3).real (A i)) * (gaussian 3).real (A i) +
        Quantile.φ (Quantile.q ((gaussian 3).real (A i))))) = ((4:ℝ)/3) * ProbabilityBounds.loss x := by
    rw [hlq]; norm_num
  rw [mul_assoc] at hl
  rw [hlq] at hl
  -- massage to loss_rationalize with α = 4/3, C = value, r = ‖z‖/sqrt C, L = loss x
  have hα : (0:ℝ) < (4:ℝ) / 3 := by norm_num
  have hnon : 0 ≤ value A - ((4:ℝ) / 3) * ‖centroid (A i)‖ ^ 2 := by
    have h2 := recentered_norm_sq (by norm_num : 2 ≤ 4) (fun j => centroid (A j)) (sum_centroid_eq_zero hA) i
    have hnn : 0 ≤ ‖recentered (fun j => centroid (A j)) i‖ ^ 2 := sq_nonneg _
    rw [h2] at hnn
    -- value A = ∑ ‖z j‖^2 by def
    change 0 ≤ (∑ j, ‖centroid (A j)‖ ^ 2) - ((4:ℝ) / 3) * ‖centroid (A i)‖ ^ 2
    -- the cast ((4:ℕ):ℝ)/(((4:ℕ):ℝ)-1) simplifies to 4/3
    convert hnn using 2
    norm_num
  have hr : (0:ℝ) ≤ ‖centroid (A i)‖ / Real.sqrt (value A) := by positivity
  have hs : 0 ≤ 1 - ((4:ℝ) / 3) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 := by
    have hsq : ‖centroid (A i)‖ ^ 2 = value A * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hCp.le]; field_simp
    rw [hsq] at hnon
    nlinarith only [hnon, hCp]
  have key := loss_rationalize hCp hα hr hs (L := ProbabilityBounds.loss x) (by
    -- C*(1-sqrt(1-α r^2)) ≤ α * loss x  from hl
    have hsqrt : Real.sqrt (value A - ((4:ℝ) / 3) * ‖centroid (A i)‖ ^ 2) =
        Real.sqrt (value A) * Real.sqrt (1 - ((4:ℝ) / 3) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) := by
      have hsq : ‖centroid (A i)‖ ^ 2 = value A * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hCp.le]; field_simp
      rw [hsq, show value A - ((4:ℝ) / 3) * (value A * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) =
          value A * (1 - ((4:ℝ) / 3) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) by ring,
        Real.sqrt_mul hCp.le]
    have ht := Real.sq_sqrt hCp.le
    have he : value A * (1 - Real.sqrt (1 - ((4:ℝ) / 3) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2)) =
        value A - Real.sqrt (value A) * Real.sqrt (value A - ((4:ℝ) / 3) * ‖centroid (A i)‖ ^ 2) := by
      rw [hsqrt]; rw [show Real.sqrt (value A) * (Real.sqrt (value A) * Real.sqrt (1 - ((4:ℝ)/3) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2)) =
        value A * Real.sqrt (1 - ((4:ℝ)/3) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) by
        rw [← mul_assoc, ← pow_two, ht]]; ring
    rw [he]
    have hcast : ((4:ℕ):ℝ) / (((4:ℕ):ℝ) - 1) = (4:ℝ) / 3 := by norm_num
    rw [hcast] at hl
    have h2 : ((4:ℝ) / (4 - 1)) = (4:ℝ) / 3 := by norm_num
    rw [h2] at hl
    exact hl)
  -- key : C * r^2 / (1+√(1-α r^2)) ≤ loss x ; need thresh*r^2/(1+√(1-4/3 r^2)) ≤ loss
  refine le_trans ?_ key
  have hden : (0:ℝ) < 1 + Real.sqrt (1 - (4 / 3 : ℝ) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC.le (sq_nonneg _)) hden.le

theorem aux_residual_pair {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hC : 9 / (8 * Real.pi) < value A) {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) :
    Real.sqrt (‖residualVector (centroid (A i)) (centroid (A j))‖ ^ 2 *
        ‖residualVector (centroid (A i)) (centroid (A l))‖ ^ 2 -
      ⟪residualVector (centroid (A i)) (centroid (A j)),
        residualVector (centroid (A i)) (centroid (A l))⟫ ^ 2) ≤
      9 * ‖centroid (A i)‖ * (1 + residualCoefficient (centroid (A i)) (centroid (A j))) *
        (1 + residualCoefficient (centroid (A i)) (centroid (A l))) /
        (2 * Real.pi * Real.sqrt (2 * Real.pi)) := by
  classical
  have hCp : 0 < value A := (by positivity : (0:ℝ) < 9 / (8 * Real.pi)).trans hC
  have hneg := aux_pairwise_lt hA hpos hcrit hspan hC
  have ha : 0 < residualCoefficient (centroid (A i)) (centroid (A j)) :=
    residualCoefficient_pos (hneg hij)
  have hb : 0 < residualCoefficient (centroid (A i)) (centroid (A l)) :=
    residualCoefficient_pos (hneg hil)
  have hz : centroid (A i) ≠ 0 := aux_hz_ne hA hpos hcrit hspan i
  have hcen : centroid (closedCell (fun j => centroid (A j)) i) = centroid (A i) :=
    centroid_congr_ae (hcrit i).symm
  by_cases hd : 0 < ‖residualVector (centroid (A i)) (centroid (A j))‖ ^ 2 *
      ‖residualVector (centroid (A i)) (centroid (A l))‖ ^ 2 -
    ⟪residualVector (centroid (A i)) (centroid (A j)),
      residualVector (centroid (A i)) (centroid (A l))⟫ ^ 2
  · apply Pair.centroid_residual_pair
      (closedCell (fun j => centroid (A j)) i) (measurableSet_closedCell _ _)
      (centroid (A i)) _ _ hz (by rw [← hcen]; rfl)
      (residual_orthogonal hz) (residual_orthogonal hz)
      (by linarith : (0:ℝ) < 1 + residualCoefficient (centroid (A i)) (centroid (A j)))
      (by linarith : (0:ℝ) < 1 + residualCoefficient (centroid (A i)) (centroid (A l))) ?_ ?_ hd
    · intro x hx
      have hh := hx j
      simp only [residualVector, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
      change ⟪centroid (A j), x⟫ + residualCoefficient (centroid (A i)) (centroid (A j)) * ⟪centroid (A i), x⟫ ≤
        (1 + residualCoefficient (centroid (A i)) (centroid (A j))) * ⟪centroid (A i), x⟫
      linarith
    · intro x hx
      have hh := hx l
      simp only [residualVector, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
      change ⟪centroid (A l), x⟫ + residualCoefficient (centroid (A i)) (centroid (A l)) * ⟪centroid (A i), x⟫ ≤
        (1 + residualCoefficient (centroid (A i)) (centroid (A l))) * ⟪centroid (A i), x⟫
      linarith
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hd)]
    positivity

theorem aux_normalized_pair {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hC : 9 / (8 * Real.pi) < value A) {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) :
    let z := fun t => (Real.sqrt (value A))⁻¹ • centroid (A t)
    ‖residualVector (z i) (z j)‖^2 * ‖residualVector (z i) (z l)‖^2 -
      ⟪residualVector (z i) (z j), residualVector (z i) (z l)⟫^2 ≤
      (3 / Real.pi)^2 * ‖z i‖^2 *
        (1 + residualCoefficient (z i) (z j))^2 * (1 + residualCoefficient (z i) (z l))^2 := by
  dsimp only
  have hCp : 0 < value A := (by positivity : (0:ℝ) < 9 / (8 * Real.pi)).trans hC
  have hs : 0 < (Real.sqrt (value A))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hCp)
  rw [residualVector_smul hs, residualVector_smul hs, residualCoefficient_smul hs, residualCoefficient_smul hs]
  have h := aux_residual_pair hA hpos hcrit hspan hC hij hil
  have hneg := aux_pairwise_lt hA hpos hcrit hspan hC
  have hb : 0 ≤ (3 / Real.pi) * (‖centroid (A i)‖ / Real.sqrt (value A)) *
      (1 + residualCoefficient (centroid (A i)) (centroid (A j))) *
      (1 + residualCoefficient (centroid (A i)) (centroid (A l))) := by
    have hj := residualCoefficient_pos (hneg hij)
    have hl := residualCoefficient_pos (hneg hil)
    positivity
  have hscaled : Real.sqrt (‖(Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A j))‖^2 *
      ‖(Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A l))‖^2 -
      ⟪(Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A j)),
        (Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A l))⟫^2) ≤
      3 / Real.pi * (‖centroid (A i)‖ / Real.sqrt (value A)) *
        (1 + residualCoefficient (centroid (A i)) (centroid (A j))) *
        (1 + residualCoefficient (centroid (A i)) (centroid (A l))) := by
    have hfactor : ∀ r : ℝ, 0 ≤ r → Real.sqrt (((Real.sqrt (value A))⁻¹ * r)^2) = (Real.sqrt (value A))⁻¹ * r := by
      intro r hr; rw [Real.sqrt_sq (by positivity)]
    -- scale h: LHS_sqrt = (value)⁻¹ * sqrt(unscaled) since gram scales by s^4... use sqrt_gram_smul
    have hgram : Real.sqrt (‖(Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A j))‖^2 *
        ‖(Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A l))‖^2 -
        ⟪(Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A j)),
          (Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A l))⟫^2) =
        (Real.sqrt (value A))⁻¹ * (Real.sqrt (value A))⁻¹ *
          Real.sqrt (‖residualVector (centroid (A i)) (centroid (A j))‖^2 * ‖residualVector (centroid (A i)) (centroid (A l))‖^2 -
            ⟪residualVector (centroid (A i)) (centroid (A j)), residualVector (centroid (A i)) (centroid (A l))⟫^2) :=
      Pair.sqrt_gram_smul (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [hgram]
    have hL : (0:ℝ) ≤ 1 + residualCoefficient (centroid (A i)) (centroid (A j)) := by
      have := residualCoefficient_pos (hneg hij); linarith
    have hM : (0:ℝ) ≤ 1 + residualCoefficient (centroid (A i)) (centroid (A l)) := by
      have := residualCoefficient_pos (hneg hil); linarith
    apply normalize_pair_constant hC (norm_nonneg _) hL hM
    exact h
  have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) hb).mpr hscaled
  rw [Real.sq_sqrt (Geometry.gram_det_nonneg _ _)] at hh
  refine hh.trans_eq ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, div_pow]
  ring

theorem aux_linear_quad {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hC : 9 / (8 * Real.pi) < value A) (i : Fin 4) :
    0.415 * (‖centroid (A i)‖ / Real.sqrt (value A)) +
      0.15 * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 ≤ (gaussian 3).real (A i) := by
  obtain ⟨x, hx, hpx, hl⟩ := aux_loss_constraint hA hpos hcrit hspan hC i
  rw [← hpx]
  have hCp : 0 < value A := (by positivity : (0:ℝ) < 9 / (8 * Real.pi)).trans hC
  have hz : centroid (A i) ≠ 0 := aux_hz_ne hA hpos hcrit hspan i
  have hr : 0 < ‖centroid (A i)‖ / Real.sqrt (value A) :=
    div_pos (norm_pos_iff.mpr hz) (Real.sqrt_pos.mpr hCp)
  have hcap : ‖centroid (A i)‖ / Real.sqrt (value A) ≤ 2 / 3 :=
    (normalized_centroid_lt_two_thirds (hA.1 i) hC).le
  have hl' : (9 / (8 * Real.pi)) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 /
      (1 + Real.sqrt (1 - (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2)) ≤ ProbabilityBounds.loss x := by
    refine le_trans ?_ hl
    have hmono : Real.sqrt (1 - (4 / 3 : ℝ) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) ≤
        Real.sqrt (1 - (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hsq0 : (0:ℝ) ≤ (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 := sq_nonneg _
      linarith
    have hden1 : (0:ℝ) < 1 + Real.sqrt (1 - (4 / 3 : ℝ) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) := by positivity
    have hden2 : (0:ℝ) < 1 + Real.sqrt (1 - (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) := by positivity
    have hnum : (0:ℝ) ≤ (9 / (8 * Real.pi)) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 := by positivity
    exact div_le_div_of_nonneg_left hnum hden1 (by linarith)
  exact (ProbabilityBounds.linear_quadratic_of_loss hr hcap hx hl').le

theorem aux_not_ge {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hC : 9 / (8 * Real.pi) < value A) : False := by
  classical
  have hCp : 0 < value A := (by positivity : (0:ℝ) < 9 / (8 * Real.pi)).trans hC
  have hs : 0 < (Real.sqrt (value A))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hCp)
  let v : Fin 4 → Space 3 := fun j => (Real.sqrt (value A))⁻¹ • centroid (A j)
  let σ := Tuple.sort (fun j => -‖v j‖)
  let z : Fin 4 → Space 3 := fun j => v (σ j)
  let P : Fin 4 → ℝ := fun j => (gaussian 3).real (A (σ j))
  have hr : ∀ j, ‖v j‖ = ‖centroid (A j)‖ / Real.sqrt (value A) := by
    intro j
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    ring
  have hz_norm : ∀ j, ‖z j‖ = ‖centroid (A (σ j))‖ / Real.sqrt (value A) := fun j => hr (σ j)
  have hnegA := aux_pairwise_lt hA hpos hcrit hspan hC
  apply four_incompatibility z P
  · -- sum zero
    dsimp [z]
    rw [Equiv.sum_comp σ]
    simp only [v, ← Finset.smul_sum, sum_centroid_eq_zero hA, smul_zero]
  · -- norm = 1
    dsimp [z]
    rw [Equiv.sum_comp σ (fun j => ‖v j‖ ^ 2)]
    simp_rw [hr, div_pow, Real.sq_sqrt hCp.le, ← Finset.sum_div]
    change value A / value A = 1
    exact div_self hCp.ne'
  · -- pos
    intro j
    exact smul_ne_zero hs.ne' (aux_hz_ne hA hpos hcrit hspan (σ j))
  · -- order
    intro i j hij
    have hh := Tuple.monotone_sort (fun j => -‖v j‖) hij
    exact neg_le_neg_iff.mp hh
  · -- obtuse
    intro i j hij
    change ⟪(Real.sqrt (value A))⁻¹ • centroid (A (σ i)), (Real.sqrt (value A))⁻¹ • centroid (A (σ j))⟫ < 0
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg hs (hnegA (σ.injective.ne hij)))
  · -- cap
    intro j
    rw [hz_norm]
    exact (normalized_centroid_lt_two_thirds (hA.1 (σ j)) hC).le
  · -- probability sum
    dsimp [P]
    rw [Equiv.sum_comp σ (fun j => (gaussian 3).real (A j))]
    exact sum_cell_probability hA
  · -- half
    intro j
    exact aux_prob_le_half hA hpos hcrit hspan (σ j)
  · -- cap3
    intro j
    rw [hz_norm]
    exact aux_cap3 hA hpos hcrit hspan hC (σ j)
  · -- linear
    intro j
    rw [hz_norm]
    exact aux_linear_quad hA hpos hcrit hspan hC (σ j)
  · -- loss
    intro j
    obtain ⟨x, hx, hpx, hl⟩ := aux_loss_constraint hA hpos hcrit hspan hC (σ j)
    refine ⟨x, hx, ?_, ?_⟩
    · exact hpx
    · rw [hz_norm]
      exact hl
  · -- pair
    intro i j l hij hil
    have h := aux_normalized_pair hA hpos hcrit hspan hC (show σ i ≠ σ j from σ.injective.ne hij)
      (show σ i ≠ σ l from σ.injective.ne hil)
    dsimp [z] at h ⊢
    exact h

theorem aux_normalize_pair_const {C z L M D : ℝ} (hC : 9 / (8 * Real.pi) ≤ C)
    (hz : 0 ≤ z) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hD : D ≤ 9 * z * L * M / (2 * Real.pi * Real.sqrt (2 * Real.pi))) :
    (Real.sqrt C)⁻¹ * (Real.sqrt C)⁻¹ * D ≤ (3 / Real.pi) * (z / Real.sqrt C) * L * M := by
  have hCp : 0 < C := (by positivity : (0:ℝ) < 9 / (8 * Real.pi)).trans_le hC
  have ht : 0 < Real.sqrt C := Real.sqrt_pos.mpr hCp
  have hq : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hp : 0 < Real.pi := Real.pi_pos
  have hh : (3:ℝ) / (2 * Real.sqrt (2 * Real.pi)) ≤ Real.sqrt C := by
    have hs2 : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hrel : ((3:ℝ) / (2 * Real.sqrt (2 * Real.pi))) ^ 2 = 9 / (8 * Real.pi) := by
      rw [div_pow, mul_pow, hs2]; ring
    have ht2 := Real.sq_sqrt hCp.le
    have hn : 0 ≤ (3:ℝ) / (2 * Real.sqrt (2 * Real.pi)) := by positivity
    nlinarith only [hrel, hC, ht2, Real.sqrt_nonneg C, sq_nonneg (Real.sqrt C - 3 / (2 * Real.sqrt (2 * Real.pi)))]
  have hh' : (3:ℝ) ≤ Real.sqrt C * (2 * Real.sqrt (2 * Real.pi)) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.sqrt (2 * Real.pi))] at hh
    linarith
  have hb : 9 / (2 * Real.pi * Real.sqrt (2 * Real.pi)) ≤ (3 / Real.pi) * Real.sqrt C := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      (9:ℝ) ≤ 3 * (Real.sqrt C * (2 * Real.sqrt (2 * Real.pi))) := by linarith only [hh']
      _ = (3 / Real.pi) * Real.sqrt C * (2 * Real.pi * Real.sqrt (2 * Real.pi)) := by field_simp
  have hDb : D ≤ (3 / Real.pi) * Real.sqrt C * z * L * M := by
    calc
      D ≤ (9 / (2 * Real.pi * Real.sqrt (2 * Real.pi))) * z * L * M := by
        convert hD using 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hz) hL) hM
  have hm := mul_le_mul_of_nonneg_left hDb
    (show (0:ℝ) ≤ (Real.sqrt C)⁻¹ * (Real.sqrt C)⁻¹ by positivity)
  apply hm.trans_eq
  have ht' : Real.sqrt C ≠ 0 := ne_of_gt ht
  have hp' : Real.pi ≠ 0 := ne_of_gt hp
  field_simp

theorem aux_residualCoefficient_nonneg {z y : Space 3} (h : ⟪z, y⟫ ≤ 0) (hz : z ≠ 0) :
    0 ≤ residualCoefficient z y := by
  unfold residualCoefficient
  exact div_nonneg (neg_nonneg.mpr h) (sq_nonneg _)

theorem aux_residual_pair_le {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hge : 9 / (8 * Real.pi) ≤ value A) {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) :
    Real.sqrt (‖residualVector (centroid (A i)) (centroid (A j))‖ ^ 2 *
        ‖residualVector (centroid (A i)) (centroid (A l))‖ ^ 2 -
      ⟪residualVector (centroid (A i)) (centroid (A j)),
        residualVector (centroid (A i)) (centroid (A l))⟫ ^ 2) ≤
      9 * ‖centroid (A i)‖ * (1 + residualCoefficient (centroid (A i)) (centroid (A j))) *
        (1 + residualCoefficient (centroid (A i)) (centroid (A l))) /
        (2 * Real.pi * Real.sqrt (2 * Real.pi)) := by
  classical
  have hle := aux_pairwise_le hA hge
  have hz : centroid (A i) ≠ 0 := aux_hz_ne hA hpos hcrit hspan i
  have ha : 0 ≤ residualCoefficient (centroid (A i)) (centroid (A j)) :=
    aux_residualCoefficient_nonneg (hle i j hij) hz
  have hb : 0 ≤ residualCoefficient (centroid (A i)) (centroid (A l)) :=
    aux_residualCoefficient_nonneg (hle i l hil) hz
  have hcen : centroid (closedCell (fun j => centroid (A j)) i) = centroid (A i) :=
    centroid_congr_ae (hcrit i).symm
  by_cases hd : 0 < ‖residualVector (centroid (A i)) (centroid (A j))‖ ^ 2 *
      ‖residualVector (centroid (A i)) (centroid (A l))‖ ^ 2 -
    ⟪residualVector (centroid (A i)) (centroid (A j)),
      residualVector (centroid (A i)) (centroid (A l))⟫ ^ 2
  · apply Pair.centroid_residual_pair
      (closedCell (fun j => centroid (A j)) i) (measurableSet_closedCell _ _)
      (centroid (A i)) _ _ hz (by rw [← hcen]; rfl)
      (residual_orthogonal hz) (residual_orthogonal hz)
      (by linarith : (0:ℝ) < 1 + residualCoefficient (centroid (A i)) (centroid (A j)))
      (by linarith : (0:ℝ) < 1 + residualCoefficient (centroid (A i)) (centroid (A l))) ?_ ?_ hd
    · intro x hx
      have hh := hx j
      simp only [residualVector, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
      change ⟪centroid (A j), x⟫ + residualCoefficient (centroid (A i)) (centroid (A j)) * ⟪centroid (A i), x⟫ ≤
        (1 + residualCoefficient (centroid (A i)) (centroid (A j))) * ⟪centroid (A i), x⟫
      linarith
    · intro x hx
      have hh := hx l
      simp only [residualVector, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
      change ⟪centroid (A l), x⟫ + residualCoefficient (centroid (A i)) (centroid (A l)) * ⟪centroid (A i), x⟫ ≤
        (1 + residualCoefficient (centroid (A i)) (centroid (A l))) * ⟪centroid (A i), x⟫
      linarith
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hd)]
    positivity

theorem aux_normalized_pair_le {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hge : 9 / (8 * Real.pi) ≤ value A) {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) :
    let z := fun t => (Real.sqrt (value A))⁻¹ • centroid (A t)
    ‖residualVector (z i) (z j)‖^2 * ‖residualVector (z i) (z l)‖^2 -
      ⟪residualVector (z i) (z j), residualVector (z i) (z l)⟫^2 ≤
      (3 / Real.pi)^2 * ‖z i‖^2 *
        (1 + residualCoefficient (z i) (z j))^2 * (1 + residualCoefficient (z i) (z l))^2 := by
  dsimp only
  have hCp : 0 < value A := (by positivity : (0:ℝ) < 9 / (8 * Real.pi)).trans_le hge
  have hs : 0 < (Real.sqrt (value A))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hCp)
  rw [residualVector_smul hs, residualVector_smul hs, residualCoefficient_smul hs, residualCoefficient_smul hs]
  have h := aux_residual_pair_le hA hpos hcrit hspan hge hij hil
  have hle := aux_pairwise_le hA hge
  have hz : centroid (A i) ≠ 0 := aux_hz_ne hA hpos hcrit hspan i
  have hb : 0 ≤ (3 / Real.pi) * (‖centroid (A i)‖ / Real.sqrt (value A)) *
      (1 + residualCoefficient (centroid (A i)) (centroid (A j))) *
      (1 + residualCoefficient (centroid (A i)) (centroid (A l))) := by
    have hj := aux_residualCoefficient_nonneg (hle i j hij) hz
    have hl := aux_residualCoefficient_nonneg (hle i l hil) hz
    positivity
  have hscaled : Real.sqrt (‖(Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A j))‖^2 *
      ‖(Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A l))‖^2 -
      ⟪(Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A j)),
        (Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A l))⟫^2) ≤
      3 / Real.pi * (‖centroid (A i)‖ / Real.sqrt (value A)) *
        (1 + residualCoefficient (centroid (A i)) (centroid (A j))) *
        (1 + residualCoefficient (centroid (A i)) (centroid (A l))) := by
    have hgram : Real.sqrt (‖(Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A j))‖^2 *
        ‖(Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A l))‖^2 -
        ⟪(Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A j)),
          (Real.sqrt (value A))⁻¹ • residualVector (centroid (A i)) (centroid (A l))⟫^2) =
        (Real.sqrt (value A))⁻¹ * (Real.sqrt (value A))⁻¹ *
          Real.sqrt (‖residualVector (centroid (A i)) (centroid (A j))‖^2 * ‖residualVector (centroid (A i)) (centroid (A l))‖^2 -
            ⟪residualVector (centroid (A i)) (centroid (A j)), residualVector (centroid (A i)) (centroid (A l))⟫^2) :=
      Pair.sqrt_gram_smul (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [hgram]
    have hL : (0:ℝ) ≤ 1 + residualCoefficient (centroid (A i)) (centroid (A j)) := by
      have := aux_residualCoefficient_nonneg (hle i j hij) hz; linarith
    have hM : (0:ℝ) ≤ 1 + residualCoefficient (centroid (A i)) (centroid (A l)) := by
      have := aux_residualCoefficient_nonneg (hle i l hil) hz; linarith
    apply aux_normalize_pair_const hge (norm_nonneg _) hL hM
    exact h
  have hh := (sq_le_sq₀ (Real.sqrt_nonneg _) hb).mpr hscaled
  rw [Real.sq_sqrt (Geometry.gram_det_nonneg _ _)] at hh
  refine hh.trans_eq ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, div_pow]
  ring

theorem aux_triple_independent {z : Fin 4 → Space 3}
    (hsum : ∑ j, z j = 0)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range z)) = 3)
    (hle : ∀ i j : Fin 4, i ≠ j → ⟪z i, z j⟫ ≤ 0)
    (hne : ∀ i, z i ≠ 0) (i : Fin 4) :
    LinearIndependent ℝ (fun j : {j : Fin 4 // j ≠ i} => z j - z i) := by
  classical
  -- differences family has 3 vectors in 3-dim space; show they span whole span(z) (dim 3)
  -- then linear independence from cardinal = finrank (Basis.mk... use LinearIndependent.of_card_eq_finrank_span?)
  have hcard : Fintype.card {j : Fin 4 // j ≠ i} = 3 := by
    simp [Fintype.card_subtype_compl (fun j : Fin 4 => j = i)]
  have hspan_diff : Submodule.span ℝ (Set.range fun j : {j : Fin 4 // j ≠ i} => z j - z i) =
      Submodule.span ℝ (Set.range z) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      by_cases hji : j = i
      · subst j
        -- z i = -(1/3) * ∑_{k≠i} (z k - z i) since sum zero: ∑_{k≠i}(z k - z i) = -z i - 3 z i = -4 z i? check: ∑_{k≠i} z k = -z i, so sum = -z i - 3 z i = -4 z i
        have hsum4 : (∑ k : {k : Fin 4 // k ≠ i}, (z k - z i)) = -(4 : ℝ) • z i := by
          have h1 : ∑ k : {k : Fin 4 // k ≠ i}, (z k - z i) =
              (∑ k : {k : Fin 4 // k ≠ i}, z k) - 3 • z i := by
            rw [Finset.sum_sub_distrib]
            simp [Finset.sum_const, hcard]
          have h2 : (∑ k : {k : Fin 4 // k ≠ i}, z k) = -z i := by
            have hh := Finset.sum_erase_add Finset.univ z (Finset.mem_univ i)
            rw [hsum] at hh
            have h3 : (∑ k ∈ Finset.univ.erase i, z k) = -z i := eq_neg_of_add_eq_zero_left hh
            rw [← h3]
            exact (Finset.sum_subtype (Finset.univ.erase i) (fun x => by simp) z).symm
          rw [h1, h2]
          simp; module
        have hmem : (∑ k : {k : Fin 4 // k ≠ i}, (z k - z i)) ∈
            Submodule.span ℝ (Set.range fun j : {j : Fin 4 // j ≠ i} => z j - z i) := by
          apply Submodule.sum_mem
          intro k _
          exact Submodule.subset_span ⟨k, rfl⟩
        rw [hsum4] at hmem
        have h4ne : (-(4:ℝ)) ≠ 0 := by norm_num
        exact (Submodule.smul_mem_iff _ h4ne).mp hmem
      · have hmem : z j - z i ∈ Submodule.span ℝ (Set.range fun j : {j : Fin 4 // j ≠ i} => z j - z i) :=
          Submodule.subset_span ⟨⟨j, hji⟩, rfl⟩
        have := Submodule.add_mem _ hmem (by
          have h2 : z i ∈ Submodule.span ℝ (Set.range fun j : {j : Fin 4 // j ≠ i} => z j - z i) := by
            have hsum4 : (∑ k : {k : Fin 4 // k ≠ i}, (z k - z i)) = -(4 : ℝ) • z i := by
              have h1 : ∑ k : {k : Fin 4 // k ≠ i}, (z k - z i) =
                  (∑ k : {k : Fin 4 // k ≠ i}, z k) - 3 • z i := by
                rw [Finset.sum_sub_distrib]
                simp [Finset.sum_const, hcard]
              have h2 : (∑ k : {k : Fin 4 // k ≠ i}, z k) = -z i := by
                have hh := Finset.sum_erase_add Finset.univ z (Finset.mem_univ i)
                rw [hsum] at hh
                have h3 : (∑ k ∈ Finset.univ.erase i, z k) = -z i := eq_neg_of_add_eq_zero_left hh
                rw [← h3]
                exact (Finset.sum_subtype (Finset.univ.erase i) (fun x => by simp) z).symm
              rw [h1, h2]
              simp; module
            have hmem2 : (∑ k : {k : Fin 4 // k ≠ i}, (z k - z i)) ∈
                Submodule.span ℝ (Set.range fun j : {j : Fin 4 // j ≠ i} => z j - z i) := by
              apply Submodule.sum_mem
              intro k _
              exact Submodule.subset_span ⟨k, rfl⟩
            rw [hsum4] at hmem2
            exact (Submodule.smul_mem_iff _ (by norm_num : (-(4:ℝ)) ≠ 0)).mp hmem2
          exact h2)
        simpa using this
  -- finrank of span of differences = 3 = card, use linearIndependent_iff_card_eq_finrank_span?
  have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : {j : Fin 4 // j ≠ i} => z j - z i)) = 3 := by
    rw [hspan_diff]; exact hspan
  rw [linearIndependent_iff_card_eq_finrank_span]
  have hset : Set.finrank ℝ (Set.range fun j : {j : Fin 4 // j ≠ i} => z j - z i) = 3 := by
    rw [Set.finrank, hspan_diff]; exact hspan
  rw [hcard, hset]


theorem aux_span_diff {z : Fin 4 → Space 3} (hsum : ∑ j, z j = 0) (i : Fin 4) :
    Submodule.span ℝ (Set.range fun j : {j : Fin 4 // j ≠ i} => z j - z i) =
      Submodule.span ℝ (Set.range z) := by
  classical
  have hcard : Fintype.card {j : Fin 4 // j ≠ i} = 3 := by
    simp [Fintype.card_subtype_compl (fun j : Fin 4 => j = i)]
  have hzi : z i ∈ Submodule.span ℝ (Set.range fun j : {j : Fin 4 // j ≠ i} => z j - z i) := by
    have hsum4 : (∑ k : {k : Fin 4 // k ≠ i}, (z k - z i)) = -(4 : ℝ) • z i := by
      have h1 : ∑ k : {k : Fin 4 // k ≠ i}, (z k - z i) =
          (∑ k : {k : Fin 4 // k ≠ i}, z k) - 3 • z i := by
        rw [Finset.sum_sub_distrib]
        simp [Finset.sum_const, hcard]
      have h2 : (∑ k : {k : Fin 4 // k ≠ i}, z k) = -z i := by
        have hh := Finset.sum_erase_add Finset.univ z (Finset.mem_univ i)
        rw [hsum] at hh
        have h3 : (∑ k ∈ Finset.univ.erase i, z k) = -z i := eq_neg_of_add_eq_zero_left hh
        rw [← h3]
        exact (Finset.sum_subtype (Finset.univ.erase i) (fun x => by simp) z).symm
      rw [h1, h2]
      simp; module
    have hmem : (∑ k : {k : Fin 4 // k ≠ i}, (z k - z i)) ∈
        Submodule.span ℝ (Set.range fun j : {j : Fin 4 // j ≠ i} => z j - z i) := by
      apply Submodule.sum_mem
      intro k _
      exact Submodule.subset_span ⟨k, rfl⟩
    rw [hsum4] at hmem
    exact (Submodule.smul_mem_iff _ (by norm_num : (-(4:ℝ)) ≠ 0)).mp hmem
  apply le_antisymm
  · exact Submodule.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hji : j = i
    · subst j; exact hzi
    · have hmem : z j - z i ∈ Submodule.span ℝ (Set.range fun j : {j : Fin 4 // j ≠ i} => z j - z i) :=
        Submodule.subset_span ⟨⟨j, hji⟩, rfl⟩
      have := Submodule.add_mem _ hmem hzi
      simpa using this

theorem aux_exists_translation {z : Fin 4 → Space 3}
    (hsum : ∑ j, z j = 0)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range z)) = 3)
    (hle : ∀ i j : Fin 4, i ≠ j → ⟪z i, z j⟫ ≤ 0)
    (hne : ∀ i, z i ≠ 0) (i : Fin 4) :
    ∃ h ∈ Submodule.span ℝ (Set.range z),
      (∀ j, j ≠ i → ⟪h, z i - z j⟫ = 1) ∧ ⟪h, z i⟫ = 3 / 4 := by
  obtain ⟨h, hh, hpair⟩ := Gram.exists_inner_values
    (fun j : {j : Fin 4 // j ≠ i} => z j - z i)
    (aux_triple_independent hsum hspan hle hne i) (fun _ => -1)
  have hpair' (j : Fin 4) (hji : j ≠ i) : ⟪h, z i - z j⟫ = 1 := by
    have hp := hpair ⟨j, hji⟩
    simp only [inner_sub_right] at hp ⊢
    linarith
  refine ⟨h, ?_, hpair', ?_⟩
  · rwa [aux_span_diff hsum i] at hh
  · have hcard3 : Fintype.card {j : Fin 4 // j ≠ i} = 3 := by
      simp [Fintype.card_subtype_compl (fun j : Fin 4 => j = i)]
    have hsum' : (∑ j : {j : Fin 4 // j ≠ i}, ⟪h, z i - z j⟫) = 3 := by
      simp only [show ∀ j : {j : Fin 4 // j ≠ i}, ⟪h, z i - z j⟫ = 1 from
        fun j => hpair' j j.property, Finset.sum_const, Finset.card_univ, hcard3]
      simp
    have e2 : (∑ j, ⟪h, z i - z j⟫) = 4 * ⟪h, z i⟫ := by
      simp only [inner_sub_right, Finset.sum_sub_distrib, ← inner_sum, hsum, inner_zero_right, sub_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have h4 : (4 • z i : Space 3) = (4:ℝ) • z i := by exact_mod_cast rfl
      rw [h4, real_inner_smul_right]
    have e1 := Gram.sum_omit_eq (fun j => ⟪h, z i - z j⟫) i (by simp)
    rw [hsum', e2] at e1
    linarith

theorem aux_loss_upper_le {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hge : 9 / (8 * Real.pi) ≤ value A) (i : Fin 4) :
    (∫ x, max (⟪centroid (A i), x⟫ -
      omittedMax (by norm_num : 2 ≤ 4) (fun j => centroid (A j)) i x) 0 ∂gaussian 3) ≤
      ((4:ℝ)/((4:ℝ)-1)) * Quantile.φ (Quantile.q ((gaussian 3).real (A i))) *
      (Quantile.q ((gaussian 3).real (A i)) * (gaussian 3).real (A i) +
        Quantile.φ (Quantile.q ((gaussian 3).real (A i)))) := by
  classical
  let : IsProbabilityMeasure (gaussian 3) := inferInstanceAs (IsProbabilityMeasure (stdGaussian (Space 3)))
  let z : Fin 4 → Space 3 := fun j => centroid (A j)
  let v : {j : Fin 4 // j ≠ i} → Space 3 := fun j => z i - z j
  have hne : Nonempty {j : Fin 4 // j ≠ i} := by
    obtain ⟨j, hj⟩ := erase_univ_nonempty (by norm_num : 2 ≤ 4) i
    exact ⟨j, Finset.ne_of_mem_erase hj⟩
  have hle : ∀ a b : Fin 4, a ≠ b → ⟪z a, z b⟫ ≤ 0 := aux_pairwise_le hA hge
  have hzsum : ∑ j, z j = 0 := sum_centroid_eq_zero hA
  obtain ⟨h, _, hh, hpair⟩ := aux_exists_translation hzsum hspan hle
    (fun t => aux_hz_ne hA hpos hcrit hspan t) i
  have hcone : EhrhardCone.cone v = closedCell z i := difference_cone_eq z i
  have hae : A i =ᵐ[gaussian 3] EhrhardCone.cone v := by
    rw [hcone]; exact hcrit i
  have hcentroid : (∫ x in EhrhardCone.cone v, x ∂gaussian 3) = z i :=
    setIntegral_congr_set hae.symm
  have hp : EhrhardCone.prob v 0 = (gaussian 3).real (A i) := by
    rw [EhrhardCone.prob_zero]
    exact congrArg ENNReal.toReal (measure_congr hae.symm)
  have he (j : {j : Fin 4 // j ≠ i}) : 0 < ⟪v j, z i⟫ := by
    dsimp [v]
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hn := hle j i j.property
    have hzi := aux_hz_ne hA hpos hcrit hspan i
    have : 0 < ‖z i‖ ^ 2 := by positivity
    nlinarith only [hn, this]
  have hβ : 0 < ⟪h, ∫ x in EhrhardCone.cone v, x ∂stdGaussian (Space 3)⟫ := by
    change 0 < ⟪h, ∫ x in EhrhardCone.cone v, x ∂gaussian 3⟫
    rw [hcentroid, hpair]
    norm_num
  have hup := EhrhardCone.integral_prob_upper v (z i) he h hβ
  change (∫ u in Set.Ioi (0:ℝ), EhrhardCone.prob v (-u • h)) ≤ _ at hup
  change _ ≤ Quantile.φ (Quantile.q (EhrhardCone.prob v 0)) *
    (Quantile.q (EhrhardCone.prob v 0) * EhrhardCone.prob v 0 +
      Quantile.φ (Quantile.q (EhrhardCone.prob v 0))) /
      ⟪h, ∫ x in EhrhardCone.cone v, x ∂gaussian 3⟫ at hup
  rw [hp, hcentroid, hpair] at hup
  have hfi : Integrable (fun x => max (⟪z i, x⟫ - omittedMax (by norm_num : 2 ≤ 4) z i x) 0) (gaussian 3) :=
    ((Integrable.const_inner _ (integrable_id_gaussian 3)).sub
      (omittedMax_integrable (by norm_num : 2 ≤ 4) z hzsum i)).sup (integrable_const 0)
  rw [hfi.integral_eq_integral_meas_le (ae_of_all _ (fun x => le_max_right _ _))]
  have heq : (∫ u in Set.Ioi (0:ℝ), (gaussian 3).real {x | u ≤ max (⟪z i, x⟫ - omittedMax (by norm_num : 2 ≤ 4) z i x) 0}) =
      ∫ u in Set.Ioi (0:ℝ), EhrhardCone.prob v (-u • h) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change (gaussian 3).real {x | u ≤ max (⟪z i, x⟫ - omittedMax (by norm_num : 2 ≤ 4) z i x) 0} = _
    rw [gap_event_eq (by norm_num : 2 ≤ 4) z i h hh hu]
    rfl
  change (∫ u in Set.Ioi (0:ℝ), (gaussian 3).real {x | u ≤ max (⟪z i, x⟫ - omittedMax (by norm_num : 2 ≤ 4) z i x) 0}) ≤ _
  rw [heq]
  convert hup using 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem aux_loss_constraint_le {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hge : 9 / (8 * Real.pi) ≤ value A) (i : Fin 4) :
    ∃ x ≥ (0:ℝ), ProbabilityBounds.p x = (gaussian 3).real (A i) ∧
      (9 / (8 * Real.pi)) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 /
        (1 + Real.sqrt (1 - (4 / 3 : ℝ) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2)) ≤
        ProbabilityBounds.loss x := by
  classical
  have hCp : 0 < value A := (by positivity : (0:ℝ) < 9 / (8 * Real.pi)).trans_le hge
  have hP1 := aux_prob_pos hpos i
  have hP2 := aux_prob_le_half hA hpos hcrit hspan i
  obtain ⟨x, hx, hpx⟩ := ProbabilityBounds.exists_p hP1 hP2
  refine ⟨x, hx, hpx, ?_⟩
  have hopt : Optimal A := aux_optimal_of_ge hA hge
  have hl := (optimal_loss_lower (by norm_num : 2 ≤ 4) hopt i).trans
    (aux_loss_upper_le hA hpos hcrit hspan hge i)
  have hlq : Quantile.φ (Quantile.q ((gaussian 3).real (A i))) *
      (Quantile.q ((gaussian 3).real (A i)) * (gaussian 3).real (A i) +
        Quantile.φ (Quantile.q ((gaussian 3).real (A i)))) = ProbabilityBounds.loss x :=
    (loss_eq_quantile ⟨hP1, by linarith⟩ hpx).symm
  rw [mul_assoc, hlq] at hl
  have hα : (0:ℝ) < (4:ℝ) / 3 := by norm_num
  have hnon : 0 ≤ value A - ((4:ℝ) / 3) * ‖centroid (A i)‖ ^ 2 := by
    have h2 := recentered_norm_sq (by norm_num : 2 ≤ 4) (fun j => centroid (A j)) (sum_centroid_eq_zero hA) i
    have hnn : 0 ≤ ‖recentered (fun j => centroid (A j)) i‖ ^ 2 := sq_nonneg _
    rw [h2] at hnn
    change 0 ≤ (∑ j, ‖centroid (A j)‖ ^ 2) - ((4:ℝ) / 3) * ‖centroid (A i)‖ ^ 2
    convert hnn using 2
    norm_num
  have hr : (0:ℝ) ≤ ‖centroid (A i)‖ / Real.sqrt (value A) := by positivity
  have hs : 0 ≤ 1 - ((4:ℝ) / 3) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 := by
    have hsq : ‖centroid (A i)‖ ^ 2 = value A * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hCp.le]; field_simp
    rw [hsq] at hnon
    nlinarith only [hnon, hCp]
  have key := loss_rationalize hCp hα hr hs (L := ProbabilityBounds.loss x) (by
    have hsqrt : Real.sqrt (value A - ((4:ℝ) / 3) * ‖centroid (A i)‖ ^ 2) =
        Real.sqrt (value A) * Real.sqrt (1 - ((4:ℝ) / 3) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) := by
      have hsq : ‖centroid (A i)‖ ^ 2 = value A * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hCp.le]; field_simp
      rw [hsq, show value A - ((4:ℝ) / 3) * (value A * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) =
          value A * (1 - ((4:ℝ) / 3) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) by ring,
        Real.sqrt_mul hCp.le]
    have ht := Real.sq_sqrt hCp.le
    have he : value A * (1 - Real.sqrt (1 - ((4:ℝ) / 3) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2)) =
        value A - Real.sqrt (value A) * Real.sqrt (value A - ((4:ℝ) / 3) * ‖centroid (A i)‖ ^ 2) := by
      rw [hsqrt]; rw [show Real.sqrt (value A) * (Real.sqrt (value A) * Real.sqrt (1 - ((4:ℝ)/3) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2)) =
        value A * Real.sqrt (1 - ((4:ℝ)/3) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) by
        rw [← mul_assoc, ← pow_two, ht]]; ring
    rw [he]
    have hcast : ((4:ℕ):ℝ) / (((4:ℕ):ℝ) - 1) = (4:ℝ) / 3 := by norm_num
    rw [hcast] at hl
    have h2 : ((4:ℝ) / (4 - 1)) = (4:ℝ) / 3 := by norm_num
    rw [h2] at hl
    exact hl)
  refine le_trans ?_ key
  have hden : (0:ℝ) < 1 + Real.sqrt (1 - (4 / 3 : ℝ) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hge (sq_nonneg _)) hden.le

theorem aux_cap3_le {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hge : 9 / (8 * Real.pi) ≤ value A) (i : Fin 4) :
    ‖centroid (A i)‖ / Real.sqrt (value A) ≤
      (8 / 3 : ℝ) * (gaussian 3).real (A i) * (1 - (gaussian 3).real (A i)) := by
  -- identical to aux_cap3 with hC := hge (sqrt_threshold ≤ version proved inline in aux_cap3? aux_cap3 used strict sqrt_threshold)
  -- Re-derive: copy aux_cap3 proof replacing sqrt_threshold hC with le version
  classical
  have hCp : 0 < value A := (by positivity : (0:ℝ) < 9 / (8 * Real.pi)).trans_le hge
  have hz : centroid (A i) ≠ 0 := aux_hz_ne hA hpos hcrit hspan i
  have hcen : centroid (closedCell (fun j => centroid (A j)) i) = centroid (A i) :=
    centroid_congr_ae (hcrit i).symm
  obtain ⟨K, hK, hcone, hP, hM⟩ := aux_exists_span_cone (sum_centroid_eq_zero hA) i hz hspan hcen
  have hp1 : 0 < (gaussian 3).real (A i) := aux_prob_pos hpos i
  have hp2 : (gaussian 3).real (A i) ≤ 1 / 2 := aux_prob_le_half hA hpos hcrit hspan i
  have hPA0 : (gaussian 3).real (A i) = (gaussian 3).real (closedCell (fun j => centroid (A j)) i) := by
    rw [measureReal_def, measureReal_def, measure_congr (hcrit i)]
  have hb := Cap.cone_three K hK hcone (by
      change (gaussian 3).real K ∈ Set.Ioo (0:ℝ) 1; rw [hP, ← hPA0]; exact ⟨hp1, by linarith⟩)
    (by change (gaussian 3).real K ≤ 1 / 2; rw [hP, ← hPA0]; exact hp2)
  change (∫ x, K.indicator (fun x : Space 3 => x 0) x ∂gaussian 3) ≤
    4 * OneCell.gaussianConst * (gaussian 3).real K * (1 - (gaussian 3).real K) at hb
  rw [hP, hM] at hb
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hCp)).mpr
  have hs : (3 / 2 : ℝ) * OneCell.gaussianConst ≤ Real.sqrt (value A) := by
    have hc2 : OneCell.gaussianConst ^ 2 = 1 / (2 * Real.pi) := by
      rw [OneCell.gaussianConst, inv_pow, Real.sq_sqrt (by positivity), one_div]
    have hc0 : 0 ≤ OneCell.gaussianConst := by unfold OneCell.gaussianConst; positivity
    have he : (3 / 2 : ℝ) ^ 2 * (1 / (2 * Real.pi)) = 9 / (8 * Real.pi) := by field_simp; ring
    have hle : ((3 / 2 : ℝ) * OneCell.gaussianConst) ^ 2 ≤ (Real.sqrt (value A)) ^ 2 := by
      rw [mul_pow, hc2, Real.sq_sqrt hCp.le, he]; exact hge
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hle
  have hh := mul_le_mul_of_nonneg_right
    (show 4 * OneCell.gaussianConst ≤ (8 / 3 : ℝ) * Real.sqrt (value A) by linarith only [hs])
    (show 0 ≤ (gaussian 3).real (A i) * (1 - (gaussian 3).real (A i)) from mul_nonneg hp1.le (by linarith only [hp2]))
  rw [← hPA0] at hb
  nlinarith only [hb, hh]

theorem aux_linear_quad_le {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hge : 9 / (8 * Real.pi) ≤ value A) (i : Fin 4) :
    0.415 * (‖centroid (A i)‖ / Real.sqrt (value A)) +
      0.15 * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 ≤ (gaussian 3).real (A i) := by
  obtain ⟨x, hx, hpx, hl⟩ := aux_loss_constraint_le hA hpos hcrit hspan hge i
  rw [← hpx]
  have hCp : 0 < value A := (by positivity : (0:ℝ) < 9 / (8 * Real.pi)).trans_le hge
  have hz : centroid (A i) ≠ 0 := aux_hz_ne hA hpos hcrit hspan i
  have hr : 0 < ‖centroid (A i)‖ / Real.sqrt (value A) :=
    div_pos (norm_pos_iff.mpr hz) (Real.sqrt_pos.mpr hCp)
  have hcap2 : ‖centroid (A i)‖ / Real.sqrt (value A) ≤ 2 / 3 := by
    have h1 := centroid_norm_sq_le (hA.1 i)
    have h2 : (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 ≤ (2 / 3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hCp.le]
      apply (div_le_iff₀ hCp).mpr
      have hpi : (0:ℝ) < Real.pi := Real.pi_pos
      have hge2 : (9:ℝ) / (8 * Real.pi) * (2 * Real.pi) ≤ value A * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hge (by positivity)
      have heq : (2 / 3 : ℝ) ^ 2 * (9 / (8 * Real.pi)) = 1 / (2 * Real.pi) := by field_simp; ring
      nlinarith only [h1, hge, hge2, heq, hpi, hCp]
    exact (sq_le_sq₀ hr.le (by norm_num)).mp h2
  have hl' : (9 / (8 * Real.pi)) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 /
      (1 + Real.sqrt (1 - (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2)) ≤ ProbabilityBounds.loss x := by
    refine le_trans ?_ hl
    have hmono : Real.sqrt (1 - (4 / 3 : ℝ) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) ≤
        Real.sqrt (1 - (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hsq0 : (0:ℝ) ≤ (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 := sq_nonneg _
      linarith
    have hden1 : (0:ℝ) < 1 + Real.sqrt (1 - (4 / 3 : ℝ) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2) := by positivity
    have hnum : (0:ℝ) ≤ (9 / (8 * Real.pi)) * (‖centroid (A i)‖ / Real.sqrt (value A)) ^ 2 := by positivity
    exact div_le_div_of_nonneg_left hnum hden1 (by linarith)
  exact (ProbabilityBounds.linear_quadratic_of_loss hr hcap2 hx hl').le

open OAI.GaussianPropeller.FourCertificates OAI.GaussianPropeller.ProbabilityBounds in
theorem aux_four_incompatibility_le (z:Fin 4→Space 3) (P:Fin 4→ℝ)
    (hsum:∑ j,z j=0) (hnorm:∑ j,‖z j‖^2=1)
    (hpos:∀ j,z j≠0) (horder:Antitone (fun j=>‖z j‖))
    (hneg:∀ j l, j≠l → ⟪z j,z l⟫≤0) (hcap:∀ j,‖z j‖≤2/3)
    (hprob:∑ j,P j=1) (hPh:∀ j,P j≤1/2)
    (hcap3:∀ j,‖z j‖≤(8/3:ℝ)*P j*(1-P j))
    (hlin:∀ j,0.415*‖z j‖+0.15*‖z j‖^2≤P j)
    (hloss:∀ j,∃ x≥(0:ℝ),ProbabilityBounds.p x=P j ∧
      (9/(8*Real.pi))*‖z j‖^2/(1+Real.sqrt (1-(4/3:ℝ)*‖z j‖^2))≤ProbabilityBounds.loss x)
    (hpair:∀ i j l, i≠j → i≠l →
      ‖residualVector (z i) (z j)‖^2*‖residualVector (z i) (z l)‖^2-
      ⟪residualVector (z i) (z j),residualVector (z i) (z l)⟫^2≤
      (3/Real.pi)^2*‖z i‖^2*(1+residualCoefficient (z i) (z j))^2*
      (1+residualCoefficient (z i) (z l))^2) : False := by
  have hn:‖z 0‖^2+‖z 1‖^2+‖z 2‖^2+‖z 3‖^2=1 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hnorm
  have hp:P 0+P 1+P 2+P 3=1 := by simpa [Fin.sum_univ_succ,add_assoc] using hprob
  have hq:∀ j,‖z j‖^2≤(2/3:ℝ)^2 := fun j=>(sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr (hcap j)
  have hquartic:∀ j, (147/500:ℝ)≤‖z j‖ → quartic ‖z j‖≤P j := by
    intro j hj
    by_cases ht:‖z j‖≤79/200
    · obtain ⟨x,hx,hpx,hl⟩:=hloss j
      rw [←hpx]
      exact (quartic_of_loss ⟨hj,ht⟩ hx hl).le
    · exact quartic_from_cap ⟨(le_of_not_ge ht),(hcap j)⟩ (hPh j) (hcap3 j)
  by_cases ht:‖z 3‖≤39/250
  · have ht2:‖z 3‖^2≤(39/250:ℝ)^2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr ht
    have h0:(147/500:ℝ)≤‖z 0‖ := by nlinarith only [hn,hq 1,hq 2,ht2,norm_nonneg (z 0)]
    have h1:(147/500:ℝ)≤‖z 1‖ := by nlinarith only [hn,hq 0,hq 2,ht2,norm_nonneg (z 1)]
    have h2:(147/500:ℝ)≤‖z 2‖ := by nlinarith only [hn,hq 0,hq 1,ht2,norm_nonneg (z 2)]
    let a:=residualCoefficient (z 3) (z 0)
    let b:=residualCoefficient (z 3) (z 1)
    let c:=residualCoefficient (z 3) (z 2)
    let u:=residualVector (z 3) (z 0)
    let v:=residualVector (z 3) (z 1)
    let w:=residualVector (z 3) (z 2)
    have ha:0≤a := aux_residualCoefficient_nonneg (hneg 3 0 (by decide)) (hpos 3)
    have hb:0≤b := aux_residualCoefficient_nonneg (hneg 3 1 (by decide)) (hpos 3)
    have hc:0≤c := aux_residualCoefficient_nonneg (hneg 3 2 (by decide)) (hpos 3)
    have habc:a+b+c=1 := by
      have hh:=residual_coefficient_sum z hsum 3 (hpos 3)
      have he:(Finset.univ.erase (3:Fin 4))={0,1,2} := by decide
      rw [he] at hh
      simpa [a,b,c,Finset.sum_insert,add_assoc] using hh
    have hs:u+v+w=0 := by
      have hh:=residual_sum z hsum 3 (hpos 3)
      have he:(Finset.univ.erase (3:Fin 4))={0,1,2} := by decide
      rw [he] at hh
      simpa [u,v,w,Finset.sum_insert,add_assoc] using hh
    obtain ⟨hD1,hD2,hD3⟩:=triangle_gram u v w hs
    have hu:‖u‖^2=‖z 0‖^2-a^2*‖z 3‖^2 := residual_norm_sq (hpos 3)
    have hv:‖v‖^2=‖z 1‖^2-b^2*‖z 3‖^2 := residual_norm_sq (hpos 3)
    have hw:‖w‖^2=‖z 2‖^2-c^2*‖z 3‖^2 := residual_norm_sq (hpos 3)
    have hH:‖u‖^2+‖v‖^2+‖w‖^2=1-‖z 3‖^2-(a^2+b^2+c^2)*‖z 3‖^2 := by
      nlinarith only [hu,hv,hw,hn]
    have he0:=hquartic 0 h0
    have he1:=hquartic 1 h1
    have he2:=hquartic 2 h2
    unfold quartic at he0 he1 he2
    have hV:(3/5:ℝ)*(‖u‖^4+‖v‖^4+‖w‖^4)≤(10003/40000:ℝ)-(83/200:ℝ)*‖z 3‖+(81/250:ℝ)*‖z 3‖^2 := by
      nlinarith only [he0,he1,he2,hlin 3,hn,hp,
        residual_fourth_le (z 3) (z 0) (hpos 3),residual_fourth_le (z 3) (z 1) (hpos 3),residual_fourth_le (z 3) (z 2) (hpos 3)]
    apply FourAlgebra.small_exclusion ⟨norm_nonneg _,ht⟩ ha hb hc habc hH hV hD3
    · exact hpair 3 0 1 (by decide) (by decide)
    · rw [hD1]; exact hpair 3 0 2 (by decide) (by decide)
    · rw [hD2]; exact hpair 3 1 2 (by decide) (by decide)
  have htlo:(39/250:ℝ)≤‖z 3‖ := (lt_of_not_ge ht).le
  have hmin:∀ j, ‖z 3‖≤‖z j‖ := fun j=>horder (show j≤3 by omega)
  have haff:∀ j,affine ‖z j‖≤P j := fun j=> affine_from_cap ⟨htlo.trans (hmin j),hcap j⟩ (hPh j) (hcap3 j)
  have ha0:=haff 0; have ha1:=haff 1; have ha2:=haff 2
  unfold affine at ha0 ha1 ha2
  by_cases ht18:‖z 3‖≤9/50
  · obtain ⟨x,hx,hpx,hl⟩:=hloss 3
    have hsmall:=small_of_loss ⟨htlo,ht18⟩ hx hl
    rw [hpx] at hsmall
    unfold small at hsmall
    have hprod:=mul_nonneg (sub_nonneg.mpr htlo) (sub_nonneg.mpr ht18)
    nlinarith only [ha0,ha1,ha2,hsmall,hn,hp,hprod,htlo,ht18]
  by_cases ht40:‖z 3‖≤2/5
  · have hlo:(9/50:ℝ)≤‖z 3‖ := (lt_of_not_ge ht18).le
    have hprod:=mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr ht40)
    nlinarith only [ha0,ha1,ha2,hlin 3,hn,hp,hprod,hlo,ht40]
  have hlarge:∀ j,large ‖z j‖≤P j := by
    intro j
    have hj:(2/5:ℝ)≤‖z j‖ := (le_of_not_ge ht40).trans (hmin j)
    by_cases hj525:‖z j‖≤21/40
    · obtain ⟨x,hx,hpx,hl⟩:=hloss j
      rw [←hpx]
      exact (large_of_loss ⟨hj,hj525⟩ hx hl).le
    · exact large_from_cap ⟨le_of_not_ge hj525,hcap j⟩ (hPh j) (hcap3 j)
  have hl0:=hlarge 0; have hl1:=hlarge 1; have hl2:=hlarge 2; have hl3:=hlarge 3
  unfold large at hl0 hl1 hl2 hl3
  nlinarith only [hl0,hl1,hl2,hl3,hn,hp]



theorem aux_not_ge_le {A : Fin 4 → Set (Space 3)} (hA : IsPartition A)
    (hpos : ∀ i, 0 < gaussian 3 (A i))
    (hcrit : ∀ i, A i =ᵐ[gaussian 3] closedCell (fun j => centroid (A j)) i)
    (hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => centroid (A j))) = 3)
    (hge : 9 / (8 * Real.pi) ≤ value A) : False := by
  classical
  have hCp : 0 < value A := (by positivity : (0:ℝ) < 9 / (8 * Real.pi)).trans_le hge
  have hs : 0 < (Real.sqrt (value A))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hCp)
  let v : Fin 4 → Space 3 := fun j => (Real.sqrt (value A))⁻¹ • centroid (A j)
  let σ := Tuple.sort (fun j => -‖v j‖)
  let z : Fin 4 → Space 3 := fun j => v (σ j)
  let P : Fin 4 → ℝ := fun j => (gaussian 3).real (A (σ j))
  have hr : ∀ j, ‖v j‖ = ‖centroid (A j)‖ / Real.sqrt (value A) := by
    intro j
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    ring
  have hz_norm : ∀ j, ‖z j‖ = ‖centroid (A (σ j))‖ / Real.sqrt (value A) := fun j => hr (σ j)
  have hleA := aux_pairwise_le hA hge
  apply aux_four_incompatibility_le z P
  · dsimp [z]
    rw [Equiv.sum_comp σ]
    simp only [v, ← Finset.smul_sum, sum_centroid_eq_zero hA, smul_zero]
  · dsimp [z]
    rw [Equiv.sum_comp σ (fun j => ‖v j‖ ^ 2)]
    simp_rw [hr, div_pow, Real.sq_sqrt hCp.le, ← Finset.sum_div]
    change value A / value A = 1
    exact div_self hCp.ne'
  · intro j
    exact smul_ne_zero hs.ne' (aux_hz_ne hA hpos hcrit hspan (σ j))
  · intro i j hij
    have hh := Tuple.monotone_sort (fun j => -‖v j‖) hij
    exact neg_le_neg_iff.mp hh
  · intro i j hij
    change ⟪(Real.sqrt (value A))⁻¹ • centroid (A (σ i)), (Real.sqrt (value A))⁻¹ • centroid (A (σ j))⟫ ≤ 0
    rw [real_inner_smul_left, real_inner_smul_right]
    have h0 := hleA (σ i) (σ j) (σ.injective.ne hij)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0)
  · intro j
    rw [hz_norm]
    have h1 := centroid_norm_sq_le (hA.1 (σ j))
    have h2 : (‖centroid (A (σ j))‖ / Real.sqrt (value A)) ^ 2 ≤ (2 / 3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hCp.le]
      apply (div_le_iff₀ hCp).mpr
      have hpi : (0:ℝ) < Real.pi := Real.pi_pos
      have hge2 : (9:ℝ) / (8 * Real.pi) * (2 * Real.pi) ≤ value A * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hge (by positivity)
      have heq : (2 / 3 : ℝ) ^ 2 * (9 / (8 * Real.pi)) = 1 / (2 * Real.pi) := by field_simp; ring
      nlinarith only [h1, hge, hge2, heq, hpi, hCp]
    exact (sq_le_sq₀ (by positivity) (by norm_num)).mp h2
  · dsimp [P]
    rw [Equiv.sum_comp σ (fun j => (gaussian 3).real (A j))]
    exact sum_cell_probability hA
  · intro j
    exact aux_prob_le_half hA hpos hcrit hspan (σ j)
  · intro j
    rw [hz_norm]
    exact aux_cap3_le hA hpos hcrit hspan hge (σ j)
  · intro j
    rw [hz_norm]
    exact aux_linear_quad_le hA hpos hcrit hspan hge (σ j)
  · intro j
    obtain ⟨x, hx, hpx, hl⟩ := aux_loss_constraint_le hA hpos hcrit hspan hge (σ j)
    refine ⟨x, hx, ?_, ?_⟩
    · exact hpx
    · rw [hz_norm]
      exact hl
  · intro i j l hij hil
    have h := aux_normalized_pair_le hA hpos hcrit hspan hge (show σ i ≠ σ j from σ.injective.ne hij)
      (show σ i ≠ σ l from σ.injective.ne hil)
    dsimp [z] at h ⊢
    exact h

end PropK4Aux


