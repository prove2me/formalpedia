-- Prove2me | Definitions.hex_dd.hex_ca.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsIsPIsogIsTjOfSectionRepData
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsIsPIsogIsTjOfSectionRepData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T04:14:00.007521+00:00
-- url     : https://prove2.me/theorems/ddca817d-8886-5a97-882d-f0a2e119df60
-- title:
--   Exists Is PIsog Is Tj Of Section Rep Data
-- statement:
--   Definitions and structural lemmas for Exists Is PIsog Is Tj Of Section Rep Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsIsPIsogIsTjOfSectionRepData.lean

import Mathlib
import Definitions.hex_e8.hex_88.Def_Development_AutomorphicArithmetic_SpecialMaps_QuotObjDefs
import Definitions.hex_a3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTypeTjIsogeniesRepresentable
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
noncomputable section
namespace UpperTheory.QO.PullIsog
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
end UpperTheory.QO.PullIsog


