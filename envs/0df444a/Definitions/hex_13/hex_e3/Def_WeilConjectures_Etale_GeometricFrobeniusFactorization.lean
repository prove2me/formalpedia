-- Prove2me | Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
-- name    : WeilConjectures_Etale_GeometricFrobeniusFactorization
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T05:30:51.553717+00:00
-- url     : https://prove2.me/theorems/13e3e733-ed8c-59eb-8a35-53bb26b6a01b
-- title:
--   The q-power Frobenius of the base change to an algebraic closure factors as geometric Frobenius times arithmetic Frobenius; geometric Frobenius acts on cohomology as the inverse of the arithmetic one
-- statement:
--   Let $k$ be a finite field of characteristic $p$ with $q$ elements, $\bar k$ an algebraic closure, $X$ a scheme over $\operatorname{Spec}k$ and $\bar X=X\times_k\bar k$ its base change, with geometric Frobenius $F=\mathrm{Fr}_X\times\mathrm{id}_{\bar k}$ (as in `BaseChange`).
--
--   - Let $\sigma:\bar k\to\bar k$, $x\mapsto x^q$, be the arithmetic Frobenius. The $q$-power Frobenius of $\operatorname{Spec}\bar k$ over $k$ is $\operatorname{Spec}\sigma$, hence an isomorphism, and so is $\tau_\sigma=\mathrm{id}_X\times\operatorname{Spec}\sigma:\bar X\to\bar X$.
--   - **Factorization.** The $q$-power Frobenius of $\bar X$, viewed as a scheme over $k$, equals $F$ followed by $\tau_\sigma$.
--   - **On cohomology.** Since the $q$-power Frobenius acts trivially on étale cohomology with constant coefficients (`FrobeniusTrivialCohomology`), for every abelian group $A$ and every $i$ the pullback along $F$ on $H^i(\bar X_{\mathrm{et}},\underline A)$ equals the pullback along $\tau_\sigma^{-1}$.
--
--   This is the relation between the Frobenius correspondence and the Frobenius substitution of the source: the Frobenius endomorphism acts on the cohomology of $\bar X$ as the inverse of the Frobenius substitution acting by transport of structure.
--
--   **Formalization Note.** Schemes live in universe $0$, $k$ in `Type`, coefficients in `Ab.{1}`; the field $\bar k$ is `AlgebraicClosure k` and $q=p^e$ is written through `Nat.card k`. Two instances are named: `isIso_Fr_Spec` and `isIso_tauSigma`.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 1.1, p. 76 (Frobenius morphism, acting on $X(\bar{\mathbb F}_q)$ as the Frobenius substitution) and 1.8, (1.8.1), pp. 79–80 (the Frobenius endomorphism is inverse to the Frobenius substitution on cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius
import Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_36.hex_86.Def_WeilConjectures_Etale_ExtNatIso
import Definitions.hex_14.hex_1c.Def_WeilConjectures_Etale_FrobeniusTrivialCohomology
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Definitions.hex_c1.hex_c0.Def_WeilConjectures_Etale_RelativeFrobeniusEtale
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The q-power Frobenius of the base change to an algebraic closure factors as geometric Frobenius times arithmetic Frobenius; geometric Frobenius acts on cohomology as the inverse of the arithmetic one -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The automorphism `id_X × Spec σ` of the base change of `X` to an algebraic closure, where `σ` is the `q`-power (arithmetic) Frobenius of the algebraic closure. -/
def tauSigma {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) : geom f ⟶ geom f :=
  pullback.map f (toBase k) f (toBase k) (𝟙 X) (Fr p (Over.mk (toBase k))) (𝟙 _) (by simp)
    (by rw [Category.comp_id]; exact (frob_comp p (toBase k) 1).symm)

/-- The base change of `X` to an algebraic closure, viewed as an object over `Spec k`. -/
abbrev geomK {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) : Over (Spec (.of k)) :=
  Over.mk (geomToSpec f ≫ toBase k)

lemma Fr_geom_fst {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) :
    Fr p (geomK f) ≫ pullback.fst f (toBase k) = pullback.fst f (toBase k) ≫ Fr p (Over.mk f) := by
  have := FiniteFields.Schemes.qPowerFrobenius_naturality p
    (Over.homMk (pullback.fst f (toBase k)) pullback.condition : geomK f ⟶ Over.mk f) 1
  exact congrArg CommaMorphism.left this

lemma Fr_geom_snd {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) :
    Fr p (geomK f) ≫ pullback.snd f (toBase k) =
      pullback.snd f (toBase k) ≫ Fr p (Over.mk (toBase k)) := by
  have := FiniteFields.Schemes.qPowerFrobenius_naturality p
    (Over.homMk (pullback.snd f (toBase k)) rfl : geomK f ⟶ Over.mk (toBase k)) 1
  exact congrArg CommaMorphism.left this

theorem Fr_geom {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) :
    Fr p (geomK f) = geomFrob p f ≫ tauSigma p f := by
  apply pullback.hom_ext
  · rw [Fr_geom_fst, Category.assoc, tauSigma, pullback.lift_fst, Category.comp_id, geomFrob,
      geomFrobPow, pullback.lift_fst]
  · rw [Fr_geom_snd, Category.assoc, tauSigma, pullback.lift_snd, geomFrob, geomFrobPow,
      pullback.lift_snd_assoc, Category.comp_id]

lemma Fr_Spec_eq (e : ℕ) (he : Nat.card k = p ^ e) :
    Fr p (Over.mk (toBase k)) = Spec.map (RingEquiv.toCommRingCatIso
      (iterateFrobeniusEquiv (AlgebraicClosure k) p e)).hom := by
  have : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  have : IsAffine (Over.mk (toBase k)).left := inferInstanceAs (IsAffine (Spec _))
  apply ext_of_isAffine
  ext a
  have h := congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso _).hom a)) (Scheme.ΓSpecIso_inv_naturality
    (RingEquiv.toCommRingCatIso (iterateFrobeniusEquiv (AlgebraicClosure k) p e)).hom)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.hom_inv_id_apply] at h
  erw [← h, Fr_app, he]
  change _ = (Scheme.ΓSpecIso _).inv (((Scheme.ΓSpecIso _).hom a) ^ p ^ e)
  rw [map_pow, Iso.hom_inv_id_apply]

/-- The `q`-power Frobenius of the spectrum of an algebraic closure of `k` is an isomorphism. -/
instance isIso_Fr_Spec : IsIso (Fr p (Over.mk (toBase k))) := by
  have := Fintype.ofFinite k
  obtain ⟨e, -, he⟩ := FiniteField.card k p
  rw [Fr_Spec_eq p e (by rw [Nat.card_eq_fintype_card, he])]
  infer_instance

/-- The arithmetic Frobenius `tauSigma` of the base change is an isomorphism. -/
instance isIso_tauSigma {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) : IsIso (tauSigma p f) := by
  unfold tauSigma
  infer_instance

theorem pullbackH_geomFrob {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (A : Ab.{1}) (i : ℕ)
    (e : FiniteFields.Etale.SmallEtaleCohomology (geom f) (const (geom f) A) i) :
    pullbackH (geomFrob p f) A i e = pullbackH (inv (tauSigma p f)) A i e := by
  have h1 : e = pullbackH (tauSigma p f) A i (pullbackH (inv (tauSigma p f)) A i e) := by
    rw [← pullbackH_comp, IsIso.hom_inv_id, pullbackH_id]
  conv_lhs => rw [h1]
  rw [← pullbackH_comp, ← Fr_geom]
  exact pullbackH_Fr p (geomToSpec f ≫ toBase k) A i _

end WeilConjectures.Etale


