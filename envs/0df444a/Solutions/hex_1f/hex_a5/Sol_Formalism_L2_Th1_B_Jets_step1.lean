-- Prove2me | solution 1 for Formalism.L2.Th1.B.Jets.step1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T11:35:52.574723+00:00
-- url     : https://prove2.me/submissions/e08481be-7e5c-46d7-b8d0-2a29d9e3afa2

import Mathlib
import Definitions.hex_ab.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementB
import Definitions.hex_10.hex_d8.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_OneAddMulDerivLogSubst
import Definitions.hex_6e.hex_6e.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_EvalSecondZeroAtVariableZero
import Definitions.hex_cd.hex_6c.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ConstantCoeffSubstOfZero
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_bc.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_InvariantDerivationSubstLawThree
import Theorems.hex_e0.hex_85.Thm_Formalism_L2_Th1_B_Jets_Dj_sub
import Theorems.hex_68.hex_67.Thm_Formalism_L2_Th1_B_Jets_Dj_X
import Theorems.hex_4e.hex_16.Thm_Formalism_L2_Th1_B_Jets_invariant_derivation_subst_law_pair
import Theorems.hex_9b.hex_cb.Thm_Formalism_L2_Th1_B_Jets_invariant_derivation_subst_law_three
import Theorems.hex_d0.hex_6c.Thm_Formalism_G_LogP_constantCoeff_subst_of_zero
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_2c.hex_59.Thm_Formalism_G_LogP_psubst_injective
import Theorems.hex_76.hex_5f.Thm_Formalism_G_LogP_psubst_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Jets
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob d1 in3)
open Formalism.G.LogP (hs2 psubst_subst constantCoeff_subst_of_zero psubst_injective)
variable {K : Type} [Field K] [CharZero K]
variable {F : MvPowerSeries (Fin 2) K} {l : PowerSeries K}
namespace Formalism.L2.Th1.B.Jets
theorem _root_.solution (hF : MvPowerSeries.constantCoeff F = 0) (hc : cob F l = 0)
    (h1 : PowerSeries.coeff 1 l = 1) (g : PowerSeries K) :
    Dj l 1 (PowerSeries.subst (U3 F) g - PowerSeries.subst (U2 F 0 2) g -
        (PowerSeries.subst (U2 F 1 2) g -
          PowerSeries.subst (MvPowerSeries.X 2 : MvPowerSeries (Fin 3) K) g)) =
      PowerSeries.subst (U3 F) (Dinv l g) - PowerSeries.subst (U2 F 1 2) (Dinv l g) := by
  simp only [Dj_sub, invariant_derivation_subst_law_three hF hc h1, Dj_X h1]
  rw [invariant_derivation_subst_law_pair hF hc h1 1 0 2 (by decide), invariant_derivation_subst_law_pair hF hc h1 1 1 2 (by decide)]
  simp
end Formalism.L2.Th1.B.Jets
