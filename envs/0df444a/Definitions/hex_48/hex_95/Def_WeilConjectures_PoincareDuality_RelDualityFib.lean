-- Prove2me | Definitions.hex_48.hex_95.Def_WeilConjectures_PoincareDuality_RelDualityFib
-- name    : WeilConjectures_PoincareDuality_RelDualityFib
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:49.86784+00:00
-- url     : https://prove2.me/theorems/48956504-6c0c-5dd8-8265-f18a0f1ce18b
-- title:
--   A smooth scheme over a field is locally a smooth curve over a smooth scheme of one dimension less
-- statement:
--   Let $f:V\to\operatorname{Spec}K$ be smooth of relative dimension $d+1$ and $v\in V$. There are an affine open $W\ni v$ of $V$, a $K$-scheme $S$ smooth of relative dimension $d$, and a morphism $p:W\to S$ smooth of relative dimension $1$ over $K$ (so $p$ followed by $S\to\operatorname{Spec}K$ is $f$ on $W$). Supporting facts: $\operatorname{Spec}$ of a standard smooth (resp. étale) ring map is smooth of the corresponding relative dimension (resp. étale); $R\to R[X_1,\dots,X_n]$ is standard smooth of relative dimension $n$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture, Part II, pp. 142 and 149, as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_57.hex_49.Thm_MvPolynomial_isStandardSmoothOfRelativeDimension_natCard
import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A smooth scheme over a field is locally a smooth curve over a smooth scheme of one dimension less -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.Fib

universe u

lemma smoothOfRelDim_SpecMap {R S : CommRingCat.{u}} (φ : R ⟶ S) (n : ℕ)
    (h : φ.hom.IsStandardSmoothOfRelativeDimension n) :
    SmoothOfRelativeDimension n (Spec.map φ) :=
  (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).mpr
    (RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)) _ h)

lemma etale_SpecMap {R S : CommRingCat.{u}} (φ : R ⟶ S) (h : φ.hom.Etale) : Etale (Spec.map φ) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr h

lemma isStandardSmooth_C (R : Type u) [CommRing R] (n : ℕ) :
    (MvPolynomial.C : R →+* MvPolynomial (Fin n) R).IsStandardSmoothOfRelativeDimension n := by
  have h := MvPolynomial.isStandardSmoothOfRelativeDimension_natCard R (Fin n)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mpr h

theorem exists_curveFibration {K : Type u} [Field K] {V : Scheme.{u}} (f : V ⟶ Spec (.of K))
    (d : ℕ) [SmoothOfRelativeDimension (d + 1) f] (v : V) :
    ∃ (W : Scheme.{u}) (h : W ⟶ V) (_ : IsOpenImmersion h) (S : Scheme.{u}) (p : W ⟶ S)
      (q : S ⟶ Spec (.of K)), IsAffine W ∧ v ∈ Set.range h ∧ SmoothOfRelativeDimension 1 p ∧
        SmoothOfRelativeDimension d q ∧ p ≫ q = h ≫ f := by
  obtain ⟨U, hU, V', hV', hv, e, hst⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d + 1) (f := f) v
  obtain ⟨g, hgC, hg⟩ := RingHom.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial hst
  let R := Γ(Spec (.of K), U)
  let ε : MvPolynomial (Fin 1) (MvPolynomial (Fin d) R) ≃ₐ[R] MvPolynomial (Fin (d + 1)) R :=
    (MvPolynomial.sumAlgEquiv R (Fin 1) (Fin d)).symm.trans
      (MvPolynomial.renameEquiv R (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 d))))
  let g' : MvPolynomial (Fin 1) (MvPolynomial (Fin d) R) →+* Γ(V, V') :=
    g.comp (ε : MvPolynomial (Fin 1) (MvPolynomial (Fin d) R) ≃+* _).toRingHom
  have hg' : g'.Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective ε.bijective) hg
  let p : Spec Γ(V, V') ⟶ Spec (.of (MvPolynomial (Fin d) R)) :=
    Spec.map (CommRingCat.ofHom g') ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C)
  let q : Spec (.of (MvPolynomial (Fin d) R)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)) ≫ hU.fromSpec
  have := etale_SpecMap (CommRingCat.ofHom g') hg'
  have := smoothOfRelDim_SpecMap (CommRingCat.ofHom (MvPolynomial.C :
    MvPolynomial (Fin d) R →+* MvPolynomial (Fin 1) (MvPolynomial (Fin d) R))) 1
    (isStandardSmooth_C _ 1)
  have := smoothOfRelDim_SpecMap (CommRingCat.ofHom (MvPolynomial.C :
    R →+* MvPolynomial (Fin d) R)) d (isStandardSmooth_C _ d)
  have hp : SmoothOfRelativeDimension (0 + 1) p := inferInstance
  have hq : SmoothOfRelativeDimension (d + 0) q := inferInstance
  have hring : CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R) ≫
      CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom g' = f.appLE U V' e := by
    ext r
    change g (ε (MvPolynomial.C (MvPolynomial.C r))) = _
    have h1 : ε (MvPolynomial.C (MvPolynomial.C r)) = MvPolynomial.C r := ε.commutes r
    rw [h1]
    exact congrArg (· r) hgC
  refine ⟨_, hV'.fromSpec, inferInstance, _, p, q, inferInstance, ?_, hp, hq, ?_⟩
  · rw [hV'.range_fromSpec]
    exact hv
  · calc p ≫ q = Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R) ≫
          CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom g') ≫ hU.fromSpec := by
          simp only [p, q, Spec.map_comp, Category.assoc]
      _ = hV'.fromSpec ≫ f := by rw [hring, IsAffineOpen.SpecMap_appLE_fromSpec]

end WeilConjectures.PoincareDuality.Fib


