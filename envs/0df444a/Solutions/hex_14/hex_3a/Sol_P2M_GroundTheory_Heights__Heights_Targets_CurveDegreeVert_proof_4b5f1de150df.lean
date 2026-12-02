-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveDegreeVert_proof_4b5f1de150df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:17:18.6869+00:00
-- url     : https://prove2.me/submissions/9b7fb948-b4e2-423f-a657-4a7ddfb30ffd

import Mathlib
import Definitions.hex_5a.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveDegreeVert
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_47.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ExistsIsSheetFinZero
import Definitions.hex_09.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveDegreeVert
import Theorems.hex_1b.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveDegreeVert_isSmoothHerm_fsLine_09ffc6e56251
import Theorems.hex_91.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveDegreeVert_sum_eq_of_transversal_49c02c2d25ad
import Theorems.hex_93.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveDegreeVert_logNorm_sameOrbit_6d28cae3f9e4
import Theorems.hex_bf.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveDegreeVert_norm_eval_curveChartMono_08314128b296
import Theorems.hex_77.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Inter_R1_proof_5e729333b915
import Theorems.hex_bc.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityAdditive_proof_017e746c1ac6
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityIndependence_proof_efef31d39b61
import Theorems.hex_e0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_SpecIntHeightFormula_proof_48f03df5f831
import Theorems.hex_a9.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Inter_arithVarZero_56f17dda19d2
import Theorems.hex_83.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Inter_cycR_eq_vertR_of_dimOne_68048616a4d8
import Theorems.hex_9e.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Inter_eval_ne_zero_of_dimOne_f8457492f4a3
import Theorems.hex_9b.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_fsLine_27a26231cd0b
import Theorems.hex_2e.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityPointsSum_holds_proof_b23824763472
import Theorems.hex_fc.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Targets_isMultiHomog_curveChartMono_8c3e1926fba1
import Theorems.hex_0e.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_AI_I2_recR_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GroundTheory.Heights₂.Heights.Inter
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveDegreeVert
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Targets.CurveDegreeVert
theorem _root_.solution : CurveDegreeVert.Statement := by
  intro K _ ι _ P A II c R b d hII hP hA hc hRP hRu hd
  have hI := hII K ι
  have hpr : P.IsPrime := hP.2.1.1
  have hL : ∀ j, IsSmoothHerm ((Fin.elim0 : Fin 0 → HermLine ι) j) := fun j => j.elim0
  have hsnoc : ∀ C : HermLine ι,
      (Fin.snoc (Fin.elim0 : Fin 0 → HermLine ι) C : Fin (0 + 1) → HermLine ι) = fun _ => C :=
    fun C => funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  have hmono : ∀ e : K → ℕ, curveChartMono c e ∉ P := by
    intro e h
    rw [curveChartMono, hpr.prod_mem_iff] at h
    obtain ⟨k, _, hk⟩ := h
    exact hc k (hpr.mem_of_pow_mem _ hk)
  set B : HermLine ι := fsLine b with hBdef
  have hB : IsSmoothHerm B := isSmoothHerm_fsLine b
  have hBa : ∀ k, B.a k = b k := fun k => rfl
  have hABa : ∀ k, (A.tensor B).a k = d k := fun k => by
    show A.a k + B.a k = d k
    rw [hBa, hd k]
  have hsd : IsSectionOn P (A.tensor B) (curveChartMono c d) :=
    ⟨d, hABa, isMultiHomog_curveChartMono c d, hmono d⟩
  have hsb : IsSectionOn P B (curveChartMono c b) := ⟨b, hBa, isMultiHomog_curveChartMono c b, hmono b⟩

  have hnz : ∀ z ∈ mcPts P, ∀ k, z ⟨k, c k⟩ ≠ 0 := by
    intro z hz k
    have hs1 : IsSectionOn P (fsLine (fun _ => 1) : HermLine ι) (curveChartMono c fun _ => 1) :=
      ⟨fun _ => 1, fun _ => rfl, isMultiHomog_curveChartMono c _, hmono _⟩
    have h1 := norm_ne_zero_iff.mpr (eval_ne_zero_of_dimOne arithVarZero hP hs1 hz)
    rw [norm_eval_curveChartMono] at h1
    have h2 := Finset.prod_ne_zero_iff.mp h1 k (Finset.mem_univ k)
    simpa using h2

  have hadd := hI.2.1 P 0 Fin.elim0 A B hP hL hA hB
  have hRd := hI.2.2 P 0 Fin.elim0 (A.tensor B) (curveChartMono c d) d hP hL
    (hA.mul hB) hABa (isMultiHomog_curveChartMono c d) (hmono d)
  have hRb := hI.2.2 P 0 Fin.elim0 B (curveChartMono c b) b hP hL hB hBa
    (isMultiHomog_curveChartMono c b) (hmono b)
  rw [hsnoc, hsnoc, hsnoc] at hadd
  rw [hsnoc] at hRd hRb
  rw [recR_eq, cycR_eq_vertR_of_dimOne arithVarZero _ hP hsd] at hRd
  rw [recR_eq, cycR_eq_vertR_of_dimOne arithVarZero _ hP hsb] at hRb

  obtain ⟨R', hR'P, hR'u, hsum⟩ := regularityPointsSum_holds.proof K ι P hP
  have hφ : (fun (j : Fin 0) (z : (Σ k, ι k) → ℂ) => Real.log (((Fin.elim0 : Fin 0 → HermLine ι) j).h z)) =
      (Fin.elim0 : Fin 0 → ((Σ k, ι k) → ℂ) → ℝ) := funext fun j => j.elim0
  have hint : ∀ (C : HermLine ι) (s : MRing ι) (e : K → ℕ), (∀ k, C.a k = e k) → IsMultiHomog s e →
      arInt P s C (Fin.elim0 : Fin 0 → HermLine ι) = ∑ t ∈ R, logNorm C s t := by
    intro C s e hCe hse
    have hinv : ∀ z z', z ∈ mcPts P → SameOrbit z z' → logNorm C s z = logNorm C s z' :=
      fun z z' _ h => logNorm_sameOrbit hCe hse h
    rw [arInt, hφ, hsum _ hinv]
    exact (sum_eq_of_transversal hRP hRu hR'P hR'u _ hinv).symm
  rw [hint _ _ d hABa (isMultiHomog_curveChartMono c d)] at hRd
  rw [hint _ _ b hBa (isMultiHomog_curveChartMono c b)] at hRb

  have hpt : ∀ t ∈ R, logNorm B (curveChartMono c b) t - logNorm (A.tensor B) (curveChartMono c d) t =
      Real.log (chartRadius A c t) := by
    intro t ht
    have hz := hRP t ht
    have hk := hnz t hz
    have hApos := A.pos t hz.1
    have hBpos := B.pos t hz.1
    have hpos : ∀ e : K → ℕ, 0 < ∏ k, ‖t ⟨k, c k⟩‖ ^ e k := fun e =>
      Finset.prod_pos fun k _ => pow_pos (norm_pos_iff.mpr (hk k)) _
    have hsplit : ∏ k, ‖t ⟨k, c k⟩‖ ^ d k =
        (∏ k, ‖t ⟨k, c k⟩‖ ^ b k) * ∏ k, ‖t ⟨k, c k⟩‖ ^ A.a k := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (norm_ne_zero_iff.mpr (hk k)), hd k, add_comm]
    unfold logNorm chartRadius
    rw [norm_eval_curveChartMono, norm_eval_curveChartMono, show (A.tensor B).h t = A.h t * B.h t from rfl,
      ← Real.log_div (div_pos (hpos b) hBpos).ne' (div_pos (hpos d) (mul_pos hApos hBpos)).ne', hsplit]
    congr 1
    have := hpos b
    have hq : 0 < ∏ k, ‖t ⟨k, c k⟩‖ ^ A.a k :=
      Finset.prod_pos fun k _ => zpow_pos (norm_pos_iff.mpr (hk k)) _
    field_simp
  rw [← Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
  linarith
end GroundTheory.Heights₂.Heights.Targets.CurveDegreeVert
