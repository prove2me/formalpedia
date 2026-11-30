-- Prove2me | solution 1 for GlobalTheory.NormSum.RatExtend.subst_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:07:58.583134+00:00
-- url     : https://prove2.me/submissions/29402242-3e93-457a-955e-6e52fe9b2298

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
import Definitions.hex_cf.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OmEqPullOfVacuum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.RatExtend
variable {D : D7}
namespace GlobalTheory.NormSum.RatExtend
theorem _root_.solution {N N' : ℕ} (u : D.what₂.Tau → Matrix (Fin N) (Fin N) ℂ)
    (u' : D.what₂.Tau → Matrix (Fin N') (Fin N') ℂ) (z w : VC D N N') :
    subst u u' (z + w) = subst u u' z + subst u u' w := by
  funext τ
  change ((u' τ).conjTranspose * (Matrix.of (z τ) + Matrix.of (w τ)) * u τ : Matrix _ _ ℂ) =
    (u' τ).conjTranspose * Matrix.of (z τ) * u τ + (u' τ).conjTranspose * Matrix.of (w τ) * u τ
  rw [Matrix.mul_add, Matrix.add_mul]
end GlobalTheory.NormSum.RatExtend
