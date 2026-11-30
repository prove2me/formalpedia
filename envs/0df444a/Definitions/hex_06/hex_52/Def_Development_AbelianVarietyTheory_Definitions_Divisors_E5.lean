-- Prove2me | Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_E5
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:00:22.159173+00:00
-- url     : https://prove2.me/theorems/06523b2d-4c3b-5cb3-96aa-199f7db13ee7
-- title:
--   E5
-- statement:
--   Definitions and structural lemmas for E5, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/E5.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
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
open scoped DirectSum TensorProduct
namespace GlobalTheory.EtC
def E5 : Prop :=
  (∀ (q : ℕ) [NeZero q] (n : ℕ), ∃ e : ∀ X : Scheme.{0}, IsUnit (q : Γ(X, ⊤)) → (GlobalTheory.Et.H (ZMod q) n X ≃+ Ht q (sch.obj X) n 0),
    ∀ {Y X : Scheme.{0}} (f : Y ⟶ X) (hX : IsUnit (q : Γ(X, ⊤))) (hY : IsUnit (q : Γ(Y, ⊤))) (x : GlobalTheory.Et.H (ZMod q) n X),
      e Y hY (GlobalTheory.Et.pull (ZMod q) n f x) = pull _ (sch.map f) _ _ (e X hX x)) ∧
  (∀ (q : ℕ) [NeZero q] (i n : ℕ), ∃ e : ∀ X : Scheme.{0}, IsUnit (q : Γ(X, ⊤)) → (GlobalTheory.Et.HMu q i n X ≃+ Ht q (sch.obj X) n i),
    ∀ {Y X : Scheme.{0}} (f : Y ⟶ X) (hX : IsUnit (q : Γ(X, ⊤))) (hY : IsUnit (q : Γ(Y, ⊤))) (x : GlobalTheory.Et.HMu q i n X),
      e Y hY (GlobalTheory.Et.pullS (ZMod q) (GlobalTheory.Et.muSheaf q i) n f x) = pull _ (sch.map f) _ _ (e X hX x)) ∧
  ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsSepClosed k], IsUnit (l : k) → ∀ n : ℕ,
    ∃ e : ∀ (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of k)), LocallyOfFiniteType p → QuasiCompact p → QuasiSeparated p →
      (GlobalTheory.Et.H ℤ_[l] n X ≃ₗ[ℤ_[l]] Hl l (sch.obj X) n 0),
    ∀ {Y X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) h1 h2 h3 h1' h2' h3' (x : GlobalTheory.Et.H ℤ_[l] n X),
      e Y (f ≫ p) h1' h2' h3' (GlobalTheory.Et.pull ℤ_[l] n f x) = pullHl l (sch.map f) n 0 (e X p h1 h2 h3 x)
def E7 : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k], IsUnit (l : k) →
  ∀ {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (p' : Y ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsProper p'] (n : ℕ) (i j : ℤ),
  ∃ e : (⨁ a : Fin (n + 1), Ht l (sch.obj X) (a : ℕ) i ⊗[ℤ] Ht l (sch.obj Y) ((n : ℤ) - (a : ℕ)) j) ≃+ Ht l (sch.obj (pullback p p')) n (i + j),
    ∀ (a : Fin (n + 1)) (x : Ht l (sch.obj X) (a : ℕ) i) (y : Ht l (sch.obj Y) ((n : ℤ) - (a : ℕ)) j),
      e (DirectSum.of (fun a : Fin (n + 1) => Ht l (sch.obj X) (a : ℕ) i ⊗[ℤ] Ht l (sch.obj Y) ((n : ℤ) - (a : ℕ)) j) a (x ⊗ₜ y)) =
        (cup l (pull _ (sch.map (pullback.fst p p')) _ _ x) (pull _ (sch.map (pullback.snd p p')) _ _ y)).cast (by ring) rfl
end GlobalTheory.EtC
end


