-- Prove2me | Definitions.hex_72.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoveringOfForallMem
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoveringOfForallMem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:06.477241+00:00
-- url     : https://prove2.me/theorems/72f5a8a7-477b-5e65-baed-ac1232ef493b
-- title:
--   Covering Of Forall Mem
-- statement:
--   Definitions and structural lemmas for Covering Of Forall Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoveringOfForallMem.lean

import Mathlib
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsZeroFreeSchOfIsEmpty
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
namespace GlobalTheory.EtC.Tr
def SplitBy {Z X V : Scheme.{0}} (f : Z ⟶ X) (y : V ⟶ X) {m : ℕ} (s : Fin m → (V ⟶ Z)) : Prop :=
  ∃ hs : ∀ j, s j ≫ f = y, IsIso (Sigma.desc (fun j => pullback.lift (s j) (𝟙 V) (by rw [hs j, Category.id_comp])) :
    ∐ (fun _ : Fin m => V) ⟶ pullback f y)
def Splits {Z X V : Scheme.{0}} (f : Z ⟶ X) (y : V ⟶ X) : Prop :=
  ∃ (m : ℕ) (s : Fin m → (V ⟶ Z)), SplitBy f y s
def splitSieve {Z X S : Scheme.{0}} (f : Z ⟶ X) (x : S ⟶ X) : Sieve S :=
  Sieve.generate (fun V (v : V ⟶ S) => Splits f (v ≫ x))
end GlobalTheory.EtC.Tr


