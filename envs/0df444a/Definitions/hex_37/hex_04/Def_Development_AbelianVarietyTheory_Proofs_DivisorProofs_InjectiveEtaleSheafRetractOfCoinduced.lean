-- Prove2me | Definitions.hex_37.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveEtaleSheafRetractOfCoinduced
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveEtaleSheafRetractOfCoinduced
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:17:24.205126+00:00
-- url     : https://prove2.me/theorems/37049a79-014f-51d4-a1c8-6534a38fc34a
-- title:
--   Injective Etale Sheaf Retract Of Coinduced
-- statement:
--   Definitions and structural lemmas for Injective Etale Sheaf Retract Of Coinduced, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveEtaleSheafRetractOfCoinduced.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ca.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace GlobalTheory.EtC.CoindRetract
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
def adj : restr φ ⊣ coind φ :=
  Adjunction.restrictFullyFaithful
    ((ModuleCat.restrictCoextendScalarsAdj.{1, 1, 1} (liftHom φ)).whiskerRight (Scheme.{0}ᵒᵖ))
    (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _) (Iso.refl _) (Iso.refl _)
instance restr_faithful : (restr φ).Faithful :=
  show (sheafCompose (Scheme.etaleTopology.{0}) (ModuleCat.restrictScalars.{1} (liftHom φ))).Faithful from inferInstance
instance restr_preservesMono : (restr φ).PreservesMonomorphisms where
  preserves {X Y} f hf := by
    haveI : Mono ((restr φ).map f).hom := by
      rw [NatTrans.mono_iff_mono_app]
      intro U
      exact (ModuleCat.restrictScalars.{1} (liftHom φ)).map_mono (f.hom.app U)
    exact Sheaf.Hom.mono_of_presheaf_mono _ _ _
instance coind_preservesMono : (coind φ).PreservesMonomorphisms := by
  haveI : (coind φ).IsRightAdjoint := (adj φ).isRightAdjoint
  infer_instance
end GlobalTheory.EtC.CoindRetract


