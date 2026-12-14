-- Prove2me | Definitions.hex_46.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegDataPeriodsBalancedMatrixAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegDataPeriodsBalancedMatrixAction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:10:43.810043+00:00
-- url     : https://prove2.me/theorems/46a79324-64a6-5ecf-833f-7d1f4b874e85
-- title:
--   Tensor Deg Data Periods Balanced Matrix Action
-- statement:
--   Definitions and structural lemmas for Tensor Deg Data Periods Balanced Matrix Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDegDataPeriodsBalancedMatrixAction.lean

import Mathlib
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
import Definitions.hex_d7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationTauBalancedOfAdjointIntMatriceStatement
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
namespace GlobalTheory.Mum.TensBal
end GlobalTheory.Mum.TensBal


