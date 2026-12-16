-- Prove2me | Definitions.hex_ee.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeFrameFiberBasis
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeFrameFiberBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:55:05.726585+00:00
-- url     : https://prove2.me/theorems/ee984128-a0a9-5ed2-8774-cb6d0178803a
-- title:
--   Lattice Frame Fiber Basis
-- statement:
--   Definitions and structural lemmas for Lattice Frame Fiber Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeFrameFiberBasis.lean

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Definitions.hex_d9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMapUnique
import Definitions.hex_4c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepAt
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open GlobalTheory.LocM.MapComp GlobalTheory.LieLocBasis GlobalTheory.ShFam.EigLoc
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
namespace GlobalTheory.LocM.LatCover
end GlobalTheory.LocM.LatCover


