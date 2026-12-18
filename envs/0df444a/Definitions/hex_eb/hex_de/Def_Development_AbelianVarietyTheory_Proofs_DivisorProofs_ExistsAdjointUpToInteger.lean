-- Prove2me | Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjointUpToInteger
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjointUpToInteger
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:53:51.957163+00:00
-- url     : https://prove2.me/theorems/ebde5fd4-a1f9-5f32-9fdf-49e4d63a7c76
-- title:
--   Exists Adjoint Up To Integer
-- statement:
--   Definitions and structural lemmas for Exists Adjoint Up To Integer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdjointUpToInteger.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassMulLeftStatement
import Definitions.hex_17.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExistsDualPairStatement
import Definitions.hex_eb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiadditiveClassEqPoincarePullbackUniqueHomStatement
import Definitions.hex_14.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareClassAdditiveInDualVariableStatement
import Definitions.hex_fb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomToDualOfMumfordClassStatement
import Definitions.hex_8c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInverseIsogeny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AV.AbVar
end GlobalTheory.AV.AbVar


