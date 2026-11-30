-- Prove2me | Definitions.hex_15.hex_88.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitRules
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitRules
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:22:58.928981+00:00
-- url     : https://prove2.me/theorems/1588f6d8-545e-5603-8630-48ba3488d99a
-- title:
--   Split Rules
-- statement:
--   Definitions and structural lemmas for Split Rules, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/SplitRules.lean

import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison
def SplitOn {X Y Z : Scheme.{0}} (p : Z ⟶ Y) (x : X ⟶ Y) {m : ℕ} (z : Fin m → (X ⟶ Z)) : Prop :=
  ∃ h : ∀ i, z i ≫ p = x, IsIso (Sigma.desc (fun i => pullback.lift (z i) (𝟙 X) (by rw [h i, Category.id_comp])) :
    ∐ (fun _ : Fin m => X) ⟶ pullback p x)
abbrev awayPt (l : ℕ) (U : Type) [CommRing U] : Spec (CommRingCat.of (Localization.Away (l : U))) ⟶ Spec (CommRingCat.of U) :=
  Spec.map (CommRingCat.ofHom (algebraMap U (Localization.Away (l : U))))
structure WDat (l : ℕ) {Y : Scheme.{0}} {J : Type} (T : J → Corr l Y) : Type 1 where
  W : Scheme.{0}
  π : W ⟶ Y
  s : ∀ j, Fin (T j).d → (W ⟶ (T j).Z)
  hs : ∀ j i, s j i ≫ (T j).p = π
  gen : ∀ (X : Scheme.{0}) (w : X ⟶ W), IsUnit (l : Γ(X, ⊤)) → ∀ j, SplitOn (T j).p (w ≫ π) fun i => w ≫ s j i
  univ : ∀ (U : Type) [CommRing U], (l : U) ∈ nonZeroDivisors U → ∀ (y : Spec (CommRingCat.of U) ⟶ Y)
    (z : ∀ j, Fin (T j).d → (Spec (CommRingCat.of U) ⟶ (T j).Z)), (∀ j i, z j i ≫ (T j).p = y) →
    (∀ j, SplitOn (T j).p (awayPt l U ≫ y) fun i => awayPt l U ≫ z j i) →
    ∃! w : Spec (CommRingCat.of U) ⟶ W, w ≫ π = y ∧ ∀ j i, w ≫ s j i = z j i
def WEx : Prop := ∀ (l : ℕ) (Y : Scheme.{0}) (J : Type) [Fintype J] (T : J → Corr l Y), Nonempty (WDat l T)
def SplitEx : Prop := ∀ (l : ℕ), l.Prime → ∀ (Y : Scheme.{0}) (T : Corr l Y) (U : Type) [CommRing U], (l : U) ∈ nonZeroDivisors U →
  (∀ x : Localization.Away (l : U), IsIntegral U x → ∃ u : U, algebraMap U _ u = x) →
  (∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of (Localization.Away (l : U)))), Etale f → Surjective f → ∃ s, s ≫ f = 𝟙 _) →
  ∀ y : Spec (CommRingCat.of U) ⟶ Y, ∃ z : Fin T.d → (Spec (CommRingCat.of U) ⟶ T.Z), (∀ i, z i ≫ T.p = y) ∧
    SplitOn T.p (awayPt l U ≫ y) fun i => awayPt l U ≫ z i
def SplitPerm : Prop := ∀ (l : ℕ) (Y : Scheme.{0}) (T : Corr l Y) (U : Type) [CommRing U], (l : U) ∈ nonZeroDivisors U →
  (∀ x : Localization.Away (l : U), IsIntegral U x → ∃ u : U, algebraMap U _ u = x) →
  ∀ (y : Spec (CommRingCat.of U) ⟶ Y) (z z' : Fin T.d → (Spec (CommRingCat.of U) ⟶ T.Z)), (∀ i, z i ≫ T.p = y) → (∀ i, z' i ≫ T.p = y) →
  (SplitOn T.p (awayPt l U ≫ y) fun i => awayPt l U ≫ z i) → (SplitOn T.p (awayPt l U ≫ y) fun i => awayPt l U ≫ z' i) →
  ∃ e : Equiv.Perm (Fin T.d) → U, CompleteOrthogonalIdempotents e ∧ ∀ (σ : Equiv.Perm (Fin T.d)) (V : Type) [CommRing V] (ρ : U →+* V),
    ρ (e σ) = 1 → ∀ i, Spec.map (CommRingCat.ofHom ρ) ≫ z' i = Spec.map (CommRingCat.ofHom ρ) ≫ z (σ i)
def SplitRules : Prop :=
  (∀ {X' X Y Z : Scheme.{0}} (p : Z ⟶ Y) (x : X ⟶ Y) (g : X' ⟶ X) {m : ℕ} (z : Fin m → (X ⟶ Z)), SplitOn p x z →
    (SplitOn p (g ≫ x) fun i => g ≫ z i) ∧ ∀ σ : Equiv.Perm (Fin m), SplitOn p x fun i => z (σ i)) ∧
  ∀ (l : ℕ) (Y : Scheme.{0}) (T : Corr l Y) (U : Y.Opens), IsAffineOpen U → ∀ (B : Type) [CommRing B]
    (y : Spec (CommRingCat.of B) ⟶ Y) (hy : ⊤ ≤ y ⁻¹ᵁ U) (z : Fin T.d → (Spec (CommRingCat.of B) ⟶ T.Z))
    (hz : ∀ i, ⊤ ≤ z i ⁻¹ᵁ (T.p ⁻¹ᵁ U)), (∀ i, z i ≫ T.p = y) → (SplitOn T.p (awayPt l B ≫ y) fun i => awayPt l B ≫ z i) →
    letI := T.alg U
    letI : Algebra Γ(Y, U) B := ((y.appLE U ⊤ hy ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom).hom).toAlgebra
    ∃ ζ : Fin T.d → (Γ(T.Z, T.p ⁻¹ᵁ U) →ₐ[Γ(Y, U)] B), SplitsAway l ζ ∧
      ∀ i a, ζ i a = ((z i).appLE (T.p ⁻¹ᵁ U) ⊤ (hz i) ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom).hom a
end UpperTheory.Ru.crystallineComparison


