-- Prove2me | Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelMap
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelMap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:40:43.65494+00:00
-- url     : https://prove2.me/theorems/62872ced-83e5-58b6-b25c-460829461695
-- title:
--   Rel Map
-- statement:
--   Definitions and structural lemmas for Rel Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RelMap.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.RelationExtension
section
variable {A E F : Type} [CommRing A] [CommRing E] [CommRing F]
def Rel (ι : A →+* E) (f : A →+* F) (π P : A) (e : E) (x : F) : Prop :=
  ∃ (a : A) (m : ℕ) (y : E), e * ι π ^ m = ι a + ι P * y ∧ x * f π ^ m = f a
end
end GlobalTheory.RelationExtension


