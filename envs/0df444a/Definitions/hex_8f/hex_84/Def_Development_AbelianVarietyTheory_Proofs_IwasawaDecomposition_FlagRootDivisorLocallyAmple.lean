-- Prove2me | Definitions.hex_8f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorLocallyAmple
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorLocallyAmple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:00:52.749154+00:00
-- url     : https://prove2.me/theorems/8f84eefb-9b9d-57fe-a453-9d4f9a74969e
-- title:
--   Flag Root Divisor Locally Ample
-- statement:
--   Definitions and structural lemmas for Flag Root Divisor Locally Ample, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRootDivisorLocallyAmple.lean

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
import Definitions.hex_c0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisorDecompositionFlagStepsStatement
import Definitions.hex_ff.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProperAffineFlagSectionsStatement
import Definitions.hex_ee.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightedProjectiveEmbeddingSepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
open scoped TensorProduct ContDiff
namespace GlobalTheory.FlagAmple
end GlobalTheory.FlagAmple


