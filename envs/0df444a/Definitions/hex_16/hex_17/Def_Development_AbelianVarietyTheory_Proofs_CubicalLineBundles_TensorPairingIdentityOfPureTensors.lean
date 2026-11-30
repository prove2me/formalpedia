-- Prove2me | Definitions.hex_16.hex_17.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorPairingIdentityOfPureTensors
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorPairingIdentityOfPureTensors
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:00:38.30224+00:00
-- url     : https://prove2.me/theorems/1617cc34-6b70-5723-ab2f-9881635785a5
-- title:
--   Tensor Pairing Identity Of Pure Tensors
-- statement:
--   Definitions and structural lemmas for Tensor Pairing Identity Of Pure Tensors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/TensorPairingIdentityOfPureTensors.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
namespace GlobalTheory.LamCalc
end GlobalTheory.LamCalc
end


