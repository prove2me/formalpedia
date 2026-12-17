-- Prove2me | Definitions.hex_ff.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReducedClosurePointFibreSquare
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReducedClosurePointFibreSquare
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:20:32.228545+00:00
-- url     : https://prove2.me/theorems/ff9a4062-8a21-5fc1-9cd1-476f60f55f14
-- title:
--   Exists Reduced Closure Point Fibre Square
-- statement:
--   Definitions and structural lemmas for Exists Reduced Closure Point Fibre Square, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsReducedClosurePointFibreSquare.lean

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoIsMonHomOfIsGtOfRangeEq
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
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
namespace GlobalTheory.FlagPush
end GlobalTheory.FlagPush


