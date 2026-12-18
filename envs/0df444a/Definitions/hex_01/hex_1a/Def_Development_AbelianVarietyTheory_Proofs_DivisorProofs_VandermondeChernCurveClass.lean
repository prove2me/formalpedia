-- Prove2me | Definitions.hex_01.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeChernCurveClass
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeChernCurveClass
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T07:02:08.512835+00:00
-- url     : https://prove2.me/theorems/011af3dc-afef-5cfe-962a-d9c36a93d37c
-- title:
--   Vandermonde Chern Curve Class
-- statement:
--   Definitions and structural lemmas for Vandermonde Chern Curve Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeChernCurveClass.lean

import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootIdx
import Definitions.hex_06.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionalGradedLineBundles
import Definitions.hex_36.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleFamilyPullbackProduct
import Definitions.hex_f7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelabelRootPowerSumAndSignsStatement
import Definitions.hex_fd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelabelFibrePointVandermondeProduct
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
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR
open GlobalTheory.BcEigen
namespace GlobalTheory.BcEigen
end GlobalTheory.BcEigen
end


