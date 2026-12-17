-- Prove2me | Definitions.hex_25.hex_16.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CuspSpan
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_CuspSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:16:18.516124+00:00
-- url     : https://prove2.me/theorems/251698e5-38f0-5d12-b39d-068a46cd77d2
-- title:
--   Cusp Span
-- statement:
--   Definitions and structural lemmas for Cusp Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/CuspSpan.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatWeightInvertiblePair
import Definitions.hex_18.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanBdLeSpace
import Definitions.hex_48.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagNonempty
import Definitions.hex_e5.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceComponentSmoothProjectiveConnectedStatement
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfGrowthOn
import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsLinearlyDisjointSpan
import Definitions.hex_cf.hex_f9.Def_Development_AutomorphicArithmetic_DivisorFrames_CuspFormWeightReduction
import Definitions.hex_b2.hex_ff.Def_Development_AutomorphicArithmetic_DivisorFrames_HolomorphicReductionSpan
import Definitions.hex_07.hex_5a.Def_Development_AutomorphicArithmetic_DivisorFrames_VanishingSectionsToroidalFlagIndependent
import Definitions.hex_d3.hex_9d.Def_Development_AutomorphicArithmetic_DivisorFrames_UnfoldingComponentLinearIndependence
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open Filter Topology
namespace GlobalTheory.CuspSpan
end GlobalTheory.CuspSpan


