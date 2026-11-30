-- Prove2me | solution 1 for Formalism.L2.Th1.D.SubstitutionCoefficientLemmas.inS_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:46:35.203904+00:00
-- url     : https://prove2.me/submissions/269915a6-d9a5-4586-be7f-fa4526104b36

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_c6.hex_29.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_IntegralPartAtVariable
import Theorems.hex_b2.hex_b4.Thm_Formalism_L2_Th1_D_SubstitutionCoefficientLemmas_inS_add
import Theorems.hex_8a.hex_cf.Thm_Formalism_L2_Th1_D_SubstitutionCoefficientLemmas_inS_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 UnrOK IsLawOfLog BetaHyp frobVar)
open MvPowerSeries
open Formalism.L2.Th1.D.SubstitutionCoefficientLemmas
open Pair InverseCommuting
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
variable {l : ℕ} {σ : K →+* K} {F be0 : MvPowerSeries (Fin 2) K}
namespace Formalism.L2.Th1.D.SubstitutionCoefficientLemmas
theorem _root_.solution (hU : UnrOK K l σ) (hF : IsLawOfLog l F) (hB : BetaHyp l F be0) {α : K}
    (hα : InS l σ be0 α) (n : ℕ) : InS l σ be0 ((n : K) * α) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact inS_zero hU hF hB
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact inS_add hU hF ⟨hB.1, hB.2.1, hB.2.2.1⟩ ih hα
end Formalism.L2.Th1.D.SubstitutionCoefficientLemmas
