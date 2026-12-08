-- Prove2me | Definitions.hex_0e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCInfOfIsDualRiemann
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCInfOfIsDualRiemann
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T17:28:08.43905+00:00
-- url     : https://prove2.me/theorems/0edb309f-e507-5ea4-a20b-d49297da7932
-- title:
--   Is CInf Of Is Dual Riemann
-- statement:
--   Definitions and structural lemmas for Is CInf Of Is Dual Riemann, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCInfOfIsDualRiemann.lean

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_01.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiAbelianExponentialAlongDisc
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtGramOfImFormConst
import Definitions.hex_23.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivOfExp
import Definitions.hex_e3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAbelianLogarithmStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology MonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff CategoryTheory.Obj MonObj
namespace GlobalTheory.HodgeSmooth
end GlobalTheory.HodgeSmooth


