-- Prove2me | Definitions.hex_29.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModifFlag
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModifFlag
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:03:53.683976+00:00
-- url     : https://prove2.me/theorems/294e32aa-3614-53fb-a6bd-f798f1933eec
-- title:
--   Exists Modif Flag
-- statement:
--   Definitions and structural lemmas for Exists Modif Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModifFlag.lean

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_41.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveSubbundleCoverStatement
import Definitions.hex_27.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagExtensionOfSubbundleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
namespace GlobalTheory.FlagModelExists
end GlobalTheory.FlagModelExists


