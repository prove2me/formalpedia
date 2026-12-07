-- Prove2me | Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFinitePartOfLift
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFinitePartOfLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:37:35.52267+00:00
-- url     : https://prove2.me/theorems/61fc0d4e-a901-5916-a9e6-2ac5cb4a686e
-- title:
--   Mem Finite Part Of Lift
-- statement:
--   Definitions and structural lemmas for Mem Finite Part Of Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemFinitePartOfLift.lean

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompare
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_5c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralRetractionLocalIntegersStatement
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFieldExtensionOfIntegralRetractionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module
namespace GlobalTheory.UseLoc.DescHf
end GlobalTheory.UseLoc.DescHf


