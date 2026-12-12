-- Prove2me | Definitions.hex_6f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveDegenerationDataIsoOfPolarisedIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveDegenerationDataIsoOfPolarisedIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:14:43.865167+00:00
-- url     : https://prove2.me/theorems/6ff8eaa4-478d-52fb-a9f0-9f2ba7062e55
-- title:
--   Primitive Degeneration Data Iso Of Polarised Iso
-- statement:
--   Definitions and structural lemmas for Primitive Degeneration Data Iso Of Polarised Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveDegenerationDataIsoOfPolarisedIso.lean

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ed.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationDegenerationDataUnique
import Definitions.hex_e7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordLambdaBilinearIntegralCombinations
import Definitions.hex_82.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoPullbackOfCoprodJoinStatement
import Definitions.hex_60.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorValEqOneOfGenericSpecDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
noncomputable section
namespace GlobalTheory.PrimPull
end GlobalTheory.PrimPull


