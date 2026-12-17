-- Prove2me | Definitions.hex_c0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenframeSpecializationUniformBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenframeSpecializationUniformBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:21:53.97341+00:00
-- url     : https://prove2.me/theorems/c0b8afd2-8c00-5eb8-81d0-fe53874aede6
-- title:
--   Eigenframe Specialization Uniform Bound
-- statement:
--   Definitions and structural lemmas for Eigenframe Specialization Uniform Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenframeSpecializationUniformBound.lean

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_97.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsPolynomialGrowthLatticeVectorArcStatement
import Definitions.hex_25.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsBoundedOutsideCmTypeOfDefiniteArcLiftStatement
import Definitions.hex_b8.hex_5e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTerFurther
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
noncomputable section
namespace GlobalTheory.ShFam.PerPoly
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.ShFam.PerPoly
namespace GlobalTheory.ShFam.PerPoly
end GlobalTheory.ShFam.PerPoly


