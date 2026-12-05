-- Prove2me | Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob
-- name    : WeilConjectures_TraceFormula_FinitenessRadicialFrob
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:56:24.095788+00:00
-- url     : https://prove2.me/theorems/7a3e4efe-6c26-5604-a2b9-0903a98d141b
-- title:
--   Relative Frobenius powers of schemes in characteristic p
-- statement:
--   - `IsFrobPow p N f F`: an endomorphism $F$ of an $\mathbb F_p$-scheme acting on points with values in rings of characteristic $p$ by the $N$-th Frobenius.
--   - `hom_ext_frob`, `frob_naturality`: such endomorphisms commute with morphisms over $\mathbb F_p$.
--   - Isomorphisms have the étale-local lifting property.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8c.hex_2b.Def_WeilConjectures_TraceFormula_FinitenessRadicialConstr
import Definitions.hex_88.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessRadicialExt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Relative Frobenius powers of schemes in characteristic p -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem etaleLocalLiftHyp_of_isIso {T' T : Scheme.{u}} (b : T' ⟶ T) [IsIso b] :
    EtaleLocalLiftHyp b := by
  intro U' f' hf' u'
  have : Etale b := MorphismProperty.of_isIso @Etale b
  refine ⟨U', f' ≫ b, inferInstance, pullback.fst _ _, ?_, ?_⟩
  · rw [← cancel_mono b, Category.assoc, pullback.condition]
  · refine ⟨pullback.lift (𝟙 U') f' (Category.id_comp _) u', ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
    rfl

variable (p : ℕ) [Fact p.Prime]

/-- `F` is the `N`-th absolute Frobenius of the `𝔽_p`-scheme `X`. -/
def IsFrobPow (N : ℕ) {X : Scheme.{0}} (f : X ⟶ Spec (.of (ZMod p))) (F : X ⟶ X) : Prop :=
  F ≫ f = f ∧ ∀ (B : Type) [CommRing B] [Algebra (ZMod p) B] [CharP B p]
    (x : Spec (.of B) ⟶ X), x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) B)) →
      Spec.map (CommRingCat.ofHom (iterateFrobenius B p N)) ≫ x = x ≫ F

lemma hom_ext_frob {X Z : Scheme.{0}} (fX : X ⟶ Spec (.of (ZMod p))) (a b : X ⟶ Z)
    (H : ∀ (B : Type) [CommRing B] [Algebra (ZMod p) B] [CharP B p] (x : Spec (.of B) ⟶ X),
      x ≫ fX = Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) B)) → x ≫ a = x ≫ b) :
    a = b := by
  have key : ∀ (R : CommRingCat.{0}) (x : Spec R ⟶ X), x ≫ a = x ≫ b := by
    intro R x
    by_cases hR : Nontrivial R
    · let ψ := Spec.preimage (x ≫ fX)
      let _ : Algebra (ZMod p) R := ψ.hom.toAlgebra
      have : CharP R p := charP_of_injective_algebraMap (algebraMap (ZMod p) R).injective p
      exact H R x (Spec.map_preimage (x ≫ fX)).symm
    · have : Subsingleton R := not_nontrivial_iff_subsingleton.1 hR
      have : IsEmpty (Spec R) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
      exact isInitialOfIsEmpty.hom_ext _ _
  exact X.affineCover.hom_ext a b fun i ↦ key _ _

variable {p}

lemma frob_naturality {N : ℕ} {X Y : Scheme.{0}} (g : X ⟶ Y) {fX : X ⟶ Spec (.of (ZMod p))}
    {fY : Y ⟶ Spec (.of (ZMod p))} (hg : g ≫ fY = fX) {FX : X ⟶ X} {FY : Y ⟶ Y}
    (hX : IsFrobPow p N fX FX) (hY : IsFrobPow p N fY FY) : FX ≫ g = g ≫ FY :=
  hom_ext_frob p fX _ _ fun B _ _ _ x hx ↦ by
    have h1 := hX.2 B x hx
    have h2 := hY.2 B (x ≫ g) (by rw [Category.assoc, hg]; exact hx)
    rw [← Category.assoc, ← h1, ← Category.assoc x g, ← h2, Category.assoc]

variable (p)

variable {p}

end WeilConjectures.TraceFormula.Finiteness


