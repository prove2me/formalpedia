-- Prove2me | Definitions.hex_dc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionOfMono
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionOfMono
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-11T06:14:15.489489+00:00
-- url     : https://prove2.me/theorems/dcb117cb-287c-5d0d-8dc9-3820f7b8000b
-- title:
--   Dvr Arc Extension Of Mono
-- statement:
--   Definitions and structural lemmas for Dvr Arc Extension Of Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrArcExtensionOfMono.lean

import Mathlib
import Definitions.hex_7e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelReps
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialDegenerationOutsideAbelianStatement
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionMonoBaseStatement
import Definitions.hex_10.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionGenericFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.ArcExt
end GlobalTheory.ArcExt


