-- Prove2me | Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedFormConeRefinement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedFormConeRefinement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:52:34.239312+00:00
-- url     : https://prove2.me/theorems/0e2b27bf-b60b-5274-a383-29247ecf45ae
-- title:
--   Balanced Form Cone Refinement
-- statement:
--   Definitions and structural lemmas for Balanced Form Cone Refinement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BalancedFormConeRefinement.lean

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralSupportFunctionStatement
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RankIncreaseOfNonSpanStatement
import Definitions.hex_ef.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformBoundSupportFunctionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
namespace GlobalTheory.PolFan.FullCone
end GlobalTheory.PolFan.FullCone


