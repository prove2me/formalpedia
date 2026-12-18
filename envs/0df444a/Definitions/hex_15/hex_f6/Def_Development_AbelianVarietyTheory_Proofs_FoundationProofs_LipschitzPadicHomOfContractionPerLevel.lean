-- Prove2me | Definitions.hex_15.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LipschitzPadicHomOfContractionPerLevel
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_LipschitzPadicHomOfContractionPerLevel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T09:56:13.168852+00:00
-- url     : https://prove2.me/theorems/15f66439-1f85-543d-920d-44a1e0c256a3
-- title:
--   Lipschitz Padic Hom Of Contraction Per Level
-- statement:
--   Definitions and structural lemmas for Lipschitz Padic Hom Of Contraction Per Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LipschitzPadicHomOfContractionPerLevel.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix


