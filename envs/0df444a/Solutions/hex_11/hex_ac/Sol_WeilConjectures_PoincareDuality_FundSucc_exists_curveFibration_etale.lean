-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSucc.exists_curveFibration_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:31.108153+00:00
-- url     : https://prove2.me/submissions/60dca9d9-2ffe-4f4e-afac-84e29c153463

import Mathlib
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_48.hex_95.Def_WeilConjectures_PoincareDuality_RelDualityFib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSucc.exists_curveFibration_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.PoincareDuality.Fib

/-- Smooth schemes are locally étale over an affine line -/
theorem _root_.solution {K : Type} [Field K] {V : Scheme.{0}} (f : V ⟶ Spec (.of K))
    (d : ℕ) [SmoothOfRelativeDimension (d + 1) f] (v : V) :
    ∃ (W : Scheme.{0}) (h : W ⟶ V) (_ : IsOpenImmersion h) (B : Type) (_ : CommRing B)
      (_ : Algebra K B) (_ : Algebra.FiniteType K B) (u : W ⟶ Spec (.of (Polynomial B)))
      (q : Spec (.of B) ⟶ Spec (.of K)),
      Etale u ∧ IsAffine W ∧ v ∈ Set.range h ∧ SmoothOfRelativeDimension d q ∧
        u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)) ≫ q = h ≫ f := by
  obtain ⟨U, hU, V', hV', hv, e, hst⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d + 1) (f := f) v

  have hUtop : U = ⊤ :=
    eq_top_iff.2 fun x _ ↦ (Subsingleton.elim (f v) x) ▸ e hv
  subst hUtop
  obtain ⟨g, hgC, hg⟩ := RingHom.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial hst
  let R := Γ(Spec (.of K), ⊤)

  let ψ : K →+* R := (Scheme.ΓSpecIso (.of K)).inv.hom
  letI : Algebra K R := ψ.toAlgebra
  have hψ : Function.Surjective ψ :=
    (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv.surjective
  haveI : Algebra.FiniteType K R :=
    Algebra.FiniteType.of_surjective (Algebra.ofId K R) hψ
  let B := MvPolynomial (Fin d) R
  haveI : Algebra.FiniteType K B := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  let ε : MvPolynomial (Fin 1) (MvPolynomial (Fin d) R) ≃ₐ[R] MvPolynomial (Fin (d + 1)) R :=
    (MvPolynomial.sumAlgEquiv R (Fin 1) (Fin d)).symm.trans
      (MvPolynomial.renameEquiv R (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 d))))
  let g' : MvPolynomial (Fin 1) B →+* Γ(V, V') :=
    g.comp (ε : MvPolynomial (Fin 1) (MvPolynomial (Fin d) R) ≃+* _).toRingHom
  have hg' : g'.Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective ε.bijective) hg

  let εP : Polynomial B ≃ₐ[B] MvPolynomial (Fin 1) B :=
    (MvPolynomial.pUnitAlgEquiv.{0, 0} B).symm.trans
      (MvPolynomial.renameEquiv B (Equiv.equivPUnit.{1, 1} (Fin 1)).symm)
  let gP : Polynomial B →+* Γ(V, V') := g'.comp (εP : Polynomial B ≃+* _).toRingHom
  have hgP : gP.Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective εP.bijective) hg'
  have hεP : ∀ b : B, εP (Polynomial.C b) = MvPolynomial.C b := fun b ↦ by
    have hc := εP.commutes b
    rwa [Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq] at hc
  let q : Spec (.of B) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* B)) ≫ hU.fromSpec
  have := etale_SpecMap (CommRingCat.ofHom gP) hgP
  have := smoothOfRelDim_SpecMap (CommRingCat.ofHom (MvPolynomial.C : R →+* B)) d
    (isStandardSmooth_C _ d)
  have hq : SmoothOfRelativeDimension (d + 0) q := inferInstance
  have hring : CommRingCat.ofHom (MvPolynomial.C : R →+* B) ≫
      CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B) ≫ CommRingCat.ofHom gP =
        f.appLE ⊤ V' e := by
    ext r
    change g (ε (εP (Polynomial.C (MvPolynomial.C r)))) = _
    rw [hεP]
    have h1 : ε (MvPolynomial.C (MvPolynomial.C r)) = MvPolynomial.C r := ε.commutes r
    rw [h1]
    exact congrArg (· r) hgC
  refine ⟨_, hV'.fromSpec, inferInstance, B, inferInstance, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom gP), q, inferInstance, inferInstance, ?_, hq, ?_⟩
  · rw [hV'.range_fromSpec]
    exact hv
  · calc Spec.map (CommRingCat.ofHom gP) ≫ Spec.map (CommRingCat.ofHom Polynomial.C) ≫ q =
          Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* B) ≫
            CommRingCat.ofHom Polynomial.C ≫ CommRingCat.ofHom gP) ≫ hU.fromSpec := by
          simp only [q, Spec.map_comp, Category.assoc]
      _ = hV'.fromSpec ≫ f := by rw [hring, IsAffineOpen.SpecMap_appLE_fromSpec]

end WeilConjectures.PoincareDuality.FundSucc
end

end
