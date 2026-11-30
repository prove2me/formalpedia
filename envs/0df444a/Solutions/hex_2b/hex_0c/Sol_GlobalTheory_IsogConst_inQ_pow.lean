-- Prove2me | solution 1 for GlobalTheory.IsogConst.inQ_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:07:59.923946+00:00
-- url     : https://prove2.me/submissions/7bf10f36-5ebe-48b9-a7be-11a54ec922b3

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_d8.hex_50.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_HasSecondLogDeriv
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicIsogenyConstantOfIsogenyFormula
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_IsogConst_inQ_mul
import Theorems.hex_93.hex_15.Thm_GlobalTheory_IsogConst_inQ_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsogConst
open PowerSeries
namespace GlobalTheory.IsogConst
theorem _root_.solution {f : PowerSeries ℂ} (hf : InQ f) (n : ℕ) : InQ (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact inQ_one
  | succ n ih => rw [pow_succ]; exact inQ_mul ih hf
end GlobalTheory.IsogConst
