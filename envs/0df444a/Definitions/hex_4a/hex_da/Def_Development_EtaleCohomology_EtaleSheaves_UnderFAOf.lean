-- Prove2me | Definitions.hex_4a.hex_da.Def_Development_EtaleCohomology_EtaleSheaves_UnderFAOf
-- name    : Development_EtaleCohomology_EtaleSheaves_UnderFAOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T09:39:23.970454+00:00
-- url     : https://prove2.me/theorems/4adaa5f0-4fdd-5d3f-9bad-45c6478a7d8b
-- title:
--   Under FAOf
-- statement:
--   Definitions and structural lemmas for Under FAOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnderFAOf.lean

import Definitions.hex_f0.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_IECompPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Cardinal
namespace LateralTheory.E.UnderFAPf
def FP (X : CommRingCat.{0}) : ObjectProperty (Under X) := fun S => S.hom.hom.FinitePresentation
def model (X : CommRingCat.{0}) (i : Σ n : ℕ, Ideal (MvPolynomial (Fin n) X)) : Under X :=
  Under.mk (CommRingCat.ofHom (algebraMap X (MvPolynomial (Fin i.1) X ⧸ i.2)))
attribute [local instance] fact_isRegular_aleph0
def FPColim : Prop := ∀ (X : CommRingCat.{0}) (S : Under X),
  ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J), (FP X).colimitsOfShape J S
end LateralTheory.E.UnderFAPf


