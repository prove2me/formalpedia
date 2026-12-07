-- Prove2me | Definitions.hex_65.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_LayerOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_LayerOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:06:06.058117+00:00
-- url     : https://prove2.me/theorems/656ddadb-ad41-5ad7-b56d-0b91d227c90b
-- title:
--   Layer Of
-- statement:
--   Definitions and structural lemmas for Layer Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/LayerOf.lean

import Mathlib
import Definitions.hex_b7.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertiaGenAlt
import Definitions.hex_a2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSolvableCmExtensionAbelianCompletion
import Definitions.hex_2f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSolvableCmExtensionSplitPlace
import Definitions.hex_bf.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAbelianOverSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
open UpperTheory.Gal.UnramifiedFromSplittingCriterion


