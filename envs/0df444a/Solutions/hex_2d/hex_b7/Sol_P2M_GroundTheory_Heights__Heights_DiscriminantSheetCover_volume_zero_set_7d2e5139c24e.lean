-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DiscriminantSheetCover_volume_zero_set_7d2e5139c24e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:12:40.364488+00:00
-- url     : https://prove2.me/submissions/ca6d993b-d394-44c9-ac50-921fd3f50d94

import Mathlib
import Definitions.hex_a1.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StDiscriminantSheetCover
import Definitions.hex_fd.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNullSmaller
import Definitions.hex_8c.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMassFinite
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Theorems.hex_e2.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_MassFinite_dim_sup_lt_0365b6bd36ff
import Theorems.hex_3b.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_MassFinite_proof_4c24bb7a8627
import Theorems.hex_3a.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_NullSmaller_proof_15fa22cfb07c
import Theorems.hex_73.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_ProjectionFormula_proof_7125d6e08770
import Theorems.hex_cb.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_SheetAreaCompare_exists_lintegral_volume_eq_e166bb9481d1
import Theorems.hex_c7.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_SheetAreaCompare_proof_7fe9fae1c792
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_81.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ZeroLocusDimH_proof_0dafe800e45e
import Theorems.hex_f5.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_space_dim_45905c840704


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.DiscriminantSheetCover
namespace GroundTheory.Heights₂.Heights.DiscriminantSheetCover
theorem _root_.solution {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (hP : P ≠ 0) :
    volume {y : Fin d → ℂ | eval y P = 0} = 0 := by
  set S := {y : Fin d → ℂ | eval y P = 0} with hSdef
  have hS : MeasurableSet S :=
    (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const).measurableSet
  have hnull : μH[((2 * d : ℕ) : ℝ)]
      (zeroSetEuc ((⊥ : Ideal (MvPolynomial (Fin d) ℂ)) ⊔ Ideal.span {P})) = 0 :=
    NullSmaller.proof d d _ (MassFinite.dim_sup_lt ⊥ Ideal.isPrime_bot (space_dim d) P
      (by simpa [Ideal.mem_bot] using hP))
  obtain ⟨c, hc⟩ := SheetAreaCompare.exists_lintegral_volume_eq d
  have h := hc (S.indicator 1)
  rw [lintegral_indicator_one hS] at h
  rw [h]
  have hae : (fun y : EuclideanSpace ℂ (Fin d) => S.indicator (1 : (Fin d → ℂ) → ENNReal) (WithLp.ofLp y))
      =ᵐ[(μH[((2 * d : ℕ) : ℝ)] : Measure (EuclideanSpace ℂ (Fin d)))] 0 := by
    refine ae_iff.2 (measure_mono_null (fun y hy => ?_) hnull)
    have hyS : WithLp.ofLp y ∈ S := by
      by_contra h'
      exact hy (by simp [Set.indicator_of_notMem h'])
    intro q hq
    rw [bot_sup_eq] at hq
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    have : eval (WithLp.ofLp y) P = 0 := hyS
    simp only [map_mul]
    rw [show (fun i => y i) = WithLp.ofLp y from rfl, this, mul_zero]
  rw [lintegral_congr_ae hae]
  simp
end GroundTheory.Heights₂.Heights.DiscriminantSheetCover
