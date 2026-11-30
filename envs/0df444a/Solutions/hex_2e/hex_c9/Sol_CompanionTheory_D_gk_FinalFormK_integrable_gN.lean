-- Prove2me | solution 1 for CompanionTheory.D.gk.FinalFormK.integrable_gN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:23:51.103213+00:00
-- url     : https://prove2.me/submissions/807015c7-f079-47ef-846d-23c50a38c2e2

import Definitions.hex_eb.hex_25.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_HasDerivAtMatrixExpZero
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Theorems.hex_62.hex_36.Thm_CompanionTheory_D_gk_FinalFormK_isHaarOn_map
import Theorems.hex_90.hex_64.Thm_CompanionTheory_D_Upq_ModEx_MG_measurableEmbedding_toM
import Theorems.hex_68.hex_cc.Thm_CompanionTheory_D_gk_Poul_IsInv_left
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_c8.hex_f5.Thm_Formalism_FourierDecayAlt_P_norm_power_integrable_sharp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.FinalFormK
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.Poul CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (InLieHpk)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace CompanionTheory.D.gk.FinalFormK
theorem _root_.solution [(haar : Measure (GM k r)).IsInvInvariant] :
    Integrable (fun g : GM k r => B.gN g.mat ^ (-(((2 * r + k + 1) ^ 2 + 1 : ℕ) : ℝ))) haar := by
  have hE := MG.measurableEmbedding_toM (hG := hGG k r)
  have hR : (haar : Measure (GM k r)).IsMulRightInvariant := by
    rw [← Measure.inv_eq_self (haar : Measure (GM k r))]; infer_instance
  have hH : B.IsHaarOn (B.GV k r) ((haar : Measure (GM k r)).map MG.toM) :=
    { conc := isHaarOn_map.2.2.1
      left := isHaarOn_map.2.2.2
      right := fun s hs => by
        have hm : Measurable (B.rmulF s : Formalism.QuantumDeterminants.Mt k r → Formalism.QuantumDeterminants.Mt k r) := by
          refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
          show Measurable fun x : Formalism.QuantumDeterminants.Mt k r => ∑ l, x i l * s l j
          fun_prop
        rw [Measure.map_map hm hE.measurable]
        have : (B.rmulF s ∘ MG.toM : GM k r → _) = MG.toM ∘ fun x => x * MG.mk (hGG k r) s hs :=
          rfl
        rw [this, ← Measure.map_map hE.measurable (measurable_mul_const _), map_mul_right_eq_self]
      finite_compact := fun K hK => by
        rw [hE.map_apply]
        exact (MG.isClosedEmbedding_mat.isCompact_preimage hK).measure_lt_top
      ne_zero := isHaarOn_map.2.1 }
  have h := Formalism.FourierDecayAlt.P.norm_power_integrable_sharp k r _ (((2 * r + k + 1) ^ 2 + 1 : ℕ) : ℝ) hH (by
    unfold B.AB
    push_cast
    nlinarith [sq_nonneg ((k : ℝ) - 1), (Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  rw [hE.lintegral_map] at h
  have hc : Continuous fun g : GM k r => B.gN g.mat :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      Complex.continuous_normSq.comp (MG.continuous_mat.matrix_elem i j))
  refine ⟨(hc.measurable.pow_const _).aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => Real.rpow_nonneg (Real.sqrt_nonneg _) _)).2 h
end CompanionTheory.D.gk.FinalFormK
