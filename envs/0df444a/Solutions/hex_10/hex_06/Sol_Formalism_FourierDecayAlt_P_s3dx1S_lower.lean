-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.s3dx1S_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:27:59.808616+00:00
-- url     : https://prove2.me/submissions/c583464a-86aa-4671-b493-d8624c28df3e

import Definitions.hex_43.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_IntegrableGNRpowOfLintegralLtTop
import Definitions.hex_65.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec
import Definitions.hex_c0.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_UnitNorm_UnrealifyRealify
import Definitions.hex_bf.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_GrowthSphericalBound
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_68.hex_b4.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_UH_mul
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_74.hex_8e.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UH_mul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_b2.hex_59.Thm_Formalism_FourierDecayAlt_P_gN_nonneg_bessel_integrability
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_aa.hex_2f.Thm_Formalism_MainNotions_InverseNormDecayBounds_normInvP
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_f3.hex_60.Thm_Formalism_MainNotions_S_Pv_Frames_UH_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_e4.hex_0f.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_mono_0518e9098f47
import Theorems.hex_fe.hex_61.Thm_PI_WUN_UH_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {μW μN : Measure (Mt k r)} {A Rr : ℝ} (hA : 0 ≤ A)
    (hR : 0 < Rr) (hae : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.2 ∈ Nset k r)
    {x : Mt k r} (hx : Matrix.of x ∈ UH (Hpk k r)) (hxR : Formalism.FourierDecayAlt.B.gN (Matrix.of x) ≤ Rr) :
    ENNReal.ofReal (Rr ^ (-A)) *
        ∫⁻ p, ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (-A)) ∂(μW.prod μN) ≤
      ∫⁻ p, ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2 * Matrix.of x) ^ (-A))
        ∂(μW.prod μN) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hae.mono fun p hp => ?_)
  have hs : Matrix.of p.1 * Matrix.of p.2 ∈ UH (Hpk k r) := PI.WUN.UH_mul hp.1.1 hp.2.1
  have hsx : Matrix.of p.1 * Matrix.of p.2 * Matrix.of x ∈ UH (Hpk k r) := PI.WUN.UH_mul hs hx
  have h1 := ((Formalism.MainNotions.InverseNormDecayBounds.normInvP k r).1 _ hsx).2
  have hsub := (Formalism.MainNotions.InverseNormDecayBounds.normInvP k r).2 (Matrix.of p.1 * Matrix.of p.2) (Matrix.of x)
  have hs0 := gN_nonneg_bessel_integrability (Matrix.of p.1 * Matrix.of p.2)
  have hle : Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2 * Matrix.of x) ≤
      Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) * Rr :=
    hsub.trans (mul_le_mul_of_nonneg_left hxR hs0)
  have hmono := Real.rpow_le_rpow_of_nonpos (by linarith) hle (by linarith : -A ≤ 0)
  rw [Real.mul_rpow hs0 hR.le] at hmono
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
  exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact hmono)
end Formalism.FourierDecayAlt.P
