-- Prove2me | Definitions.hex_db.hex_67.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SubDataPointsCorrespondRepData
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_SubDataPointsCorrespondRepData
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T10:42:53.420551+00:00
-- url     : https://prove2.me/theorems/db67e7b1-372a-5c39-bee4-a673dd9aff67
-- title:
--   Sub Data Points Correspond Rep Data
-- statement:
--   Definitions and structural lemmas for Sub Data Points Correspond Rep Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SubDataPointsCorrespondRepData.lean

import Definitions.hex_06.hex_ee.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsogenyKernelPointsIffOfIsPIsog
import Definitions.hex_de.hex_b6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsIsoOfPIsogenyKernelEq
import Definitions.hex_e8.hex_88.Def_Development_AutomorphicArithmetic_SpecialMaps_QuotObjDefs
import Definitions.hex_a3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTypeTjIsogeniesRepresentable
import Definitions.hex_ed.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPIsogenyOfSimilitudePullbackObjectsStatement
import Definitions.hex_ac.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeomClausesIff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel UpperTheory.QO
namespace UpperTheory.KernelTorsionPullback
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
end UpperTheory.KernelTorsionPullback


