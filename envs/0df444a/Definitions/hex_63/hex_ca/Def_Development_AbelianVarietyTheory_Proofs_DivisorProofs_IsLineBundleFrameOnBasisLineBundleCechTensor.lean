-- Prove2me | Definitions.hex_63.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineBundleFrameOnBasisLineBundleCechTensor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineBundleFrameOnBasisLineBundleCechTensor
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:31:05.904132+00:00
-- url     : https://prove2.me/theorems/63ca7fd7-cb87-5ec8-8760-b096bc2132ec
-- title:
--   Is Line Bundle Frame On Basis Line Bundle Cech Tensor
-- statement:
--   Definitions and structural lemmas for Is Line Bundle Frame On Basis Line Bundle Cech Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLineBundleFrameOnBasisLineBundleCechTensor.lean

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LBObs
end GlobalTheory.LBObs


