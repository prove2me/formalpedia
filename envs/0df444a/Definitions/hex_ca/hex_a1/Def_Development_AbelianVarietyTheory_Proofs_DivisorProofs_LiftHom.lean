-- Prove2me | Definitions.hex_ca.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHom
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:53.387027+00:00
-- url     : https://prove2.me/theorems/caa1c7fd-2f2b-57d2-b3c0-4a8123c873aa
-- title:
--   Lift Hom
-- statement:
--   Definitions and structural lemmas for Lift Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftHom.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace GlobalTheory.EtC
def liftHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) : ULift.{1} R →+* ULift.{1} S :=
  (ULift.ringEquiv.symm : S ≃+* ULift.{1} S).toRingHom.comp (φ.comp (ULift.ringEquiv : ULift.{1} R ≃+* R).toRingHom)
instance {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    (ModuleCat.coextendScalars.{1, 1, 1} (liftHom φ)).IsRightAdjoint :=
  (ModuleCat.restrictCoextendScalarsAdj.{1, 1, 1} (liftHom φ)).isRightAdjoint
def coind {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) : Shv R ⥤ Shv S :=
  sheafCompose _ (ModuleCat.coextendScalars.{1, 1, 1} (liftHom φ))
end GlobalTheory.EtC
end


