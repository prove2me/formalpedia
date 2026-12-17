-- Prove2me | Definitions.hex_15.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosDefQuadraticFormHom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosDefQuadraticFormHom
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:39:38.974473+00:00
-- url     : https://prove2.me/theorems/15c0d647-7aa0-5b48-a99b-3d93f110845f
-- title:
--   Exists Pos Def Quadratic Form Hom
-- statement:
--   Definitions and structural lemmas for Exists Pos Def Quadratic Form Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosDefQuadraticFormHom.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_6c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExistsAmpleClass
import Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegOneLeftCompSelf
import Definitions.hex_f2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfDimEqZeroStatement
import Definitions.hex_f5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberMultilinearSymmStatement
import Definitions.hex_fb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyMumfordClassBilinearStatement
import Definitions.hex_ee.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmplePullbackIntersectionDegreePosOfNeZeroStatement
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordClassSymmetricPullbackQuadraticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AV.AbVar
end GlobalTheory.AV.AbVar


