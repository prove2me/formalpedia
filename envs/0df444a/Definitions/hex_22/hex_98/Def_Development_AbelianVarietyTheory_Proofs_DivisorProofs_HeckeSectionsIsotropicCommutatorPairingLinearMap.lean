-- Prove2me | Definitions.hex_22.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeSectionsIsotropicCommutatorPairingLinearMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeSectionsIsotropicCommutatorPairingLinearMap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T02:15:49.385526+00:00
-- url     : https://prove2.me/theorems/22983557-5a5a-561d-b9ba-d9daa41858a0
-- title:
--   Hecke Sections Isotropic Commutator Pairing Linear Map
-- statement:
--   Definitions and structural lemmas for Hecke Sections Isotropic Commutator Pairing Linear Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeSectionsIsotropicCommutatorPairingLinearMap.lean

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommutatorPairingValueHeckePointsStatement
import Definitions.hex_64.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingHeckePointsPowEqOneStatement
import Definitions.hex_76.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingHeckePointsGeometricEqOneStatement
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchemeRootOfUnityEqOneOfGeometricPointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT.Hecke
end GlobalTheory.UPel.HT.Hecke


