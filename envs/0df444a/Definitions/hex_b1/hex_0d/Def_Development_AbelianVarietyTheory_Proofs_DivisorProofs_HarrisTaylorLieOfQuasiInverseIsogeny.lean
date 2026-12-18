-- Prove2me | Definitions.hex_b1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieOfQuasiInverseIsogeny
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieOfQuasiInverseIsogeny
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T03:28:37.171929+00:00
-- url     : https://prove2.me/theorems/b10dfd80-af58-58ca-ae50-eb47aaed2214
-- title:
--   Harris Taylor Lie Of Quasi Inverse Isogeny
-- statement:
--   Definitions and structural lemmas for Harris Taylor Lie Of Quasi Inverse Isogeny, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLieOfQuasiInverseIsogeny.lean

import Mathlib
import Definitions.hex_1e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInv
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteEtaleSurjectiveOfIsQuasiInv
import Definitions.hex_ca.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionsOfEtaleGaloisQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
namespace GlobalTheory.UPel.HT.ES
end GlobalTheory.UPel.HT.ES


