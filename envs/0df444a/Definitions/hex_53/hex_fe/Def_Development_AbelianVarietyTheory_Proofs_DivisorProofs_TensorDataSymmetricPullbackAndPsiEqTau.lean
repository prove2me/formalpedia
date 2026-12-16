-- Prove2me | Definitions.hex_53.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataSymmetricPullbackAndPsiEqTau
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataSymmetricPullbackAndPsiEqTau
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:57:18.861485+00:00
-- url     : https://prove2.me/theorems/53fec14a-f8cb-5906-b057-8754eccf7b26
-- title:
--   Tensor Data Symmetric Pullback And Psi Eq Tau
-- statement:
--   Definitions and structural lemmas for Tensor Data Symmetric Pullback And Psi Eq Tau, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataSymmetricPullbackAndPsiEqTau.lean

import Mathlib
import Definitions.hex_a2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfMulComp
import Definitions.hex_2d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescalePsiW0
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiInOfIsPowDeg
import Definitions.hex_d5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorTransferThroughTensorIsoStatement
import Definitions.hex_b3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataMumfordSideGeneratorValuesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.TensPsi
end GlobalTheory.TensPsi


