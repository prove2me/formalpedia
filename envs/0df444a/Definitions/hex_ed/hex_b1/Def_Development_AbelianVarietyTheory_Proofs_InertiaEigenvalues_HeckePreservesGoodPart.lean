-- Prove2me | Definitions.hex_ed.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckePreservesGoodPart
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckePreservesGoodPart
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:57:40.235217+00:00
-- url     : https://prove2.me/theorems/edb1f3b9-cf66-50aa-b858-c69b4b264c03
-- title:
--   Hecke Preserves Good Part
-- statement:
--   Definitions and structural lemmas for Hecke Preserves Good Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckePreservesGoodPart.lean

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw
open scoped TensorProduct
namespace GlobalTheory.HkGoodStable
end GlobalTheory.HkGoodStable


