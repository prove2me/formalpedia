-- Prove2me | Definitions.hex_5d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCocycleEqCoboundaryAddLogDerivativesMod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCocycleEqCoboundaryAddLogDerivativesMod
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:13:21.482485+00:00
-- url     : https://prove2.me/theorems/5d1430d9-72dc-5265-9890-7c64b94dcc44
-- title:
--   Cech Cocycle Eq Coboundary Add Log Derivatives Mod
-- statement:
--   Definitions and structural lemmas for Cech Cocycle Eq Coboundary Add Log Derivatives Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechCocycleEqCoboundaryAddLogDerivativesMod.lean

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_41.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCocycleMemCoboundaryAddMaximalSmulStatement
import Definitions.hex_36.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreCechCocycleInTangentSpanStatement
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCocycleConditionLogDerivativeTransitionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LogKS Formalism.L2.Pj


