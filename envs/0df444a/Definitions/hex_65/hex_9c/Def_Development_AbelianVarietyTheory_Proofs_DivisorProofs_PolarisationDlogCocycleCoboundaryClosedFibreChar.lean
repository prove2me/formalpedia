-- Prove2me | Definitions.hex_65.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationDlogCocycleCoboundaryClosedFibreChar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationDlogCocycleCoboundaryClosedFibreChar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:50:40.009475+00:00
-- url     : https://prove2.me/theorems/659c74f9-ab9a-5fbc-863d-d853040c1052
-- title:
--   Polarisation Dlog Cocycle Coboundary Closed Fibre Char
-- statement:
--   Definitions and structural lemmas for Polarisation Dlog Cocycle Coboundary Closed Fibre Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisationDlogCocycleCoboundaryClosedFibreChar.lean

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_e9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCocycleConditionLogDerivativeTransition
import Definitions.hex_5b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCocycleIsCoboundaryOfIsCoboundarySubcover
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
set_option autoImplicit false
namespace GlobalTheory.ChartCob
end GlobalTheory.ChartCob


