-- Prove2me | Definitions.hex_7b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EnvelopingMapSurjective
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_EnvelopingMapSurjective
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:15:01.615602+00:00
-- url     : https://prove2.me/theorems/7bd3e837-83e2-52c3-b58a-c5f56630496a
-- title:
--   Enveloping Map Surjective
-- statement:
--   Definitions and structural lemmas for Enveloping Map Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EnvelopingMapSurjective.lean

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GlobalTheory.EnvWords
end GlobalTheory.EnvWords


