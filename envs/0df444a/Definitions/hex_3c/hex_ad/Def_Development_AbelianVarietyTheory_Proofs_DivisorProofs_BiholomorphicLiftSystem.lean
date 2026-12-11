-- Prove2me | Definitions.hex_3c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiholomorphicLiftSystem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiholomorphicLiftSystem
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-11T05:38:01.118486+00:00
-- url     : https://prove2.me/theorems/3cad7b68-ced5-58ee-99c1-e73f6be6c4a0
-- title:
--   Biholomorphic Lift System
-- statement:
--   Definitions and structural lemmas for Biholomorphic Lift System, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BiholomorphicLiftSystem.lean

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
namespace GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.UPel.HT


