-- Prove2me | Definitions.hex_27.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReduceToAffineSource
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReduceToAffineSource
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:41:37.028199+00:00
-- url     : https://prove2.me/theorems/27e0d65f-e460-58e9-8147-4b9eb0088b2a
-- title:
--   Reduce To Affine Source
-- statement:
--   Definitions and structural lemmas for Reduce To Affine Source, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ReduceToAffineSource.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
namespace GlobalTheory.EtDescentAff
variable {X U Y : Scheme.{0}} (u : U ⟶ X) (p : Y ⟶ U)
  (θ : ∀ (T : Scheme.{0}) (a b : T ⟶ U), a ≫ u = b ≫ u →
    {y : T ⟶ Y // y ≫ p = a} → {y : T ⟶ Y // y ≫ p = b})
def Rel {T : Scheme.{0}} (y₁ y₂ : T ⟶ Y) : Prop :=
  ∃ h : (y₁ ≫ p) ≫ u = (y₂ ≫ p) ≫ u, (θ T (y₁ ≫ p) (y₂ ≫ p) h ⟨y₁, rfl⟩).1 = y₂
variable {u p θ}
end GlobalTheory.EtDescentAff
namespace GlobalTheory.EtDescentAff
variable {X U Y : Scheme.{0}} (u : U ⟶ X) (p : Y ⟶ U)
  (θ : ∀ (T : Scheme.{0}) (a b : T ⟶ U), a ≫ u = b ≫ u →
    {y : T ⟶ Y // y ≫ p = a} → {y : T ⟶ Y // y ≫ p = b})
noncomputable def thetaPull {U' : Scheme.{0}} (ι : U' ⟶ U) (T : Scheme.{0}) (a b : T ⟶ U')
    (h : a ≫ (ι ≫ u) = b ≫ (ι ≫ u))
    (y : {y : T ⟶ pullback p ι // y ≫ pullback.snd p ι = a}) :
    {y : T ⟶ pullback p ι // y ≫ pullback.snd p ι = b} :=
  ⟨pullback.lift (θ T (a ≫ ι) (b ≫ ι) (by simpa only [Category.assoc] using h)
      ⟨y.1 ≫ pullback.fst p ι, by rw [Category.assoc, pullback.condition, ← Category.assoc, y.2]⟩).1 b
    (θ T (a ≫ ι) (b ≫ ι) (by simpa only [Category.assoc] using h)
      ⟨y.1 ≫ pullback.fst p ι, by rw [Category.assoc, pullback.condition, ← Category.assoc, y.2]⟩).2,
    pullback.lift_snd _ _ _⟩
variable {u p θ}
end GlobalTheory.EtDescentAff
namespace GlobalTheory.EtDescentAff
end GlobalTheory.EtDescentAff


