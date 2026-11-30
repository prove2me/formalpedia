-- Prove2me | Definitions.hex_cf.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OmEqPullOfVacuum
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_OmEqPullOfVacuum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:18:56.021068+00:00
-- url     : https://prove2.me/theorems/cfdcedd4-334e-5713-97a1-d23efce5d850
-- title:
--   Om Eq Pull Of Vacuum
-- statement:
--   Definitions and structural lemmas for Om Eq Pull Of Vacuum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OmEqPullOfVacuum.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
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
namespace GlobalTheory.NormSum.RatExtend
variable {D : D7}
section Theta
variable {T : Tor D} {N N' : ℕ}
end Theta
def subst {N N' : ℕ} (u : D.what₂.Tau → Matrix (Fin N) (Fin N) ℂ) (u' : D.what₂.Tau → Matrix (Fin N') (Fin N') ℂ)
    (z : VC D N N') : VC D N N' :=
  fun τ => ((u' τ).conjTranspose * Matrix.of (z τ) * u τ : Matrix _ _ ℂ)
end GlobalTheory.NormSum.RatExtend


