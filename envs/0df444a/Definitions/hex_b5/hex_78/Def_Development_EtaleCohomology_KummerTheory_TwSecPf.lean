-- Prove2me | Definitions.hex_b5.hex_78.Def_Development_EtaleCohomology_KummerTheory_TwSecPf
-- name    : Development_EtaleCohomology_KummerTheory_TwSecPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:22:54.489225+00:00
-- url     : https://prove2.me/theorems/b57862aa-7593-501f-a44c-3d63e532a3b1
-- title:
--   Tw Sec Pf
-- statement:
--   Definitions and structural lemmas for Tw Sec Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSecPf.lean

import Definitions.hex_48.hex_de.Def_Development_EtaleCohomology_KummerTheory_TwSecPfGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.KummerTheory
def PrimTors : Prop := ∀ (q : ℕ) [NeZero q] (B : Type) [CommRing B], SH B → IsUnit (q : B) →
  Nonempty (Prim q B) ∧ ∀ (i : ℤ) (ζ : Prim q B), Function.Bijective fun t : ZMod q =>
    (ULift.up t : ULift.{1} (ZMod q)) • (Submodule.Quotient.mk (Finsupp.single ζ (1 : ULift.{1} (ZMod q))) :
      (Prim q B →₀ ULift.{1} (ZMod q)) ⧸ twRel q i B)
def SecSH : Prop := ∀ (A : Type) [CommRing A], SH A → ∀ (R : Type) [CommRing R]
  (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R)), Function.Bijective (ofRings.sec M (Spec (CommRingCat.of A)))
end LateralTheory.KummerTheory


