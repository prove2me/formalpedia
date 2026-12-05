-- Prove2me | Definitions.hex_af.hex_e7.Def_WeilConjectures_Etale_FreeSystem
-- name    : WeilConjectures_Etale_FreeSystem
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:45:30.718465+00:00
-- url     : https://prove2.me/theorems/afe79d28-ad99-5405-aa36-80f32c4b9abd
-- title:
--   Free ℓ-adic systems of cohomology groups
-- statement:
--   A `FreeSystem X i r` identifies the groups $H^i(X,\mathbb Z/\ell^{\nu+1})$ with $(\mathbb Z/\ell^{\nu+1})^r$ compatibly with reductions. Then $H^i(X,\mathbb Z_\ell)\simeq\mathbb Z_\ell^r$ (`hintEquiv`) and $H^i(X,\mathbb Q_\ell)\simeq\mathbb Q_\ell^r$, so $H^i(X,\mathbb Q_\ell)$ has dimension $r$; a compatible pullback acts by an $\ell$-adic matrix.
-- source:
--   Milne, Lectures on Étale Cohomology, §19 (ℓ-adic cohomology as a limit); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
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
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_4e.hex_65.Def_WeilConjectures_Etale_PadicSystemsComplement
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Free ℓ-adic systems of cohomology groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime]

structure FreeSystem (X : Scheme.{u}) (i r : ℕ) where

  e : ∀ ν, Hfin ℓ X ν i ≃+ (Fin r → ZMod (ℓ ^ (ν + 1)))

  compat : ∀ ν (x : Hfin ℓ X (ν + 1) i) (j : Fin r),
    e ν (redH ℓ X ν i x) j = redZ ν (e (ν + 1) x j)

variable {ℓ} {X : Scheme.{u}} {i r : ℕ} (S : FreeSystem ℓ X i r)

namespace FreeSystem

lemma comp_compat (x : Hint ℓ X i) (j : Fin r) (ν : ℕ) :
    redZ ν (S.e (ν + 1) (x.1 (ν + 1)) j) = S.e ν (x.1 ν) j := by
  rw [← S.compat, x.2 ν]

def toFun' (x : Hint ℓ X i) : Fin r → ℤ_[ℓ] :=
  fun j ↦ padicLimit (fun ν ↦ S.e ν (x.1 ν) j) (S.comp_compat x j)

lemma toZModPow_toFun' (x : Hint ℓ X i) (j : Fin r) (ν : ℕ) :
    PadicInt.toZModPow (ν + 1) (S.toFun' x j) = S.e ν (x.1 ν) j :=
  toZModPow_padicLimit _ _ ν

def invFun' (v : Fin r → ℤ_[ℓ]) : Hint ℓ X i :=
  ⟨fun ν ↦ (S.e ν).symm (fun j ↦ PadicInt.toZModPow (ν + 1) (v j)), fun ν ↦ by
    apply (S.e ν).injective
    funext j
    rw [AddEquiv.apply_symm_apply, S.compat, AddEquiv.apply_symm_apply, redZ_toZModPow]⟩

lemma e_invFun' (v : Fin r → ℤ_[ℓ]) (ν : ℕ) (j : Fin r) :
    S.e ν ((S.invFun' v).1 ν) j = PadicInt.toZModPow (ν + 1) (v j) := by
  simp [invFun']

lemma ext_hint {x y : Hint ℓ X i} (h : ∀ ν j, S.e ν (x.1 ν) j = S.e ν (y.1 ν) j) : x = y :=
  Subtype.ext (funext fun ν ↦ (S.e ν).injective (funext (h ν)))

def hintEquiv : Hint ℓ X i ≃ₗ[ℤ_[ℓ]] (Fin r → ℤ_[ℓ]) where
  toFun := S.toFun'
  invFun := S.invFun'
  left_inv x := S.ext_hint fun ν j ↦ by rw [e_invFun', toZModPow_toFun']
  right_inv v := funext fun j ↦ padicLimit_unique _ _ _ fun ν ↦ by rw [e_invFun']
  map_add' x y := funext fun j ↦ padicLimit_unique _ _ _ fun ν ↦ by
    simp only [Pi.add_apply, map_add, toZModPow_toFun', Submodule.coe_add]
  map_smul' c x := funext fun j ↦ padicLimit_unique _ _ _ fun ν ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, toZModPow_toFun', RingHom.id_apply,
      SetLike.val_smul, Pi.smul_apply]
    rw [padic_smul_def]
    have h := congr_fun (map_zmod_smul (dvd_refl _) (S.e ν).toAddMonoidHom
      (PadicInt.toZModPow (ν + 1) c) (x.1 ν)) j
    rw [ZMod.castHom_self] at h
    simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] at h
    exact h.symm

lemma hintEquiv_apply (x : Hint ℓ X i) (j : Fin r) (ν : ℕ) :
    PadicInt.toZModPow (ν + 1) (S.hintEquiv x j) = S.e ν (x.1 ν) j :=
  S.toZModPow_toFun' x j ν

def hratEquiv : Hrat ℓ X i ≃ₗ[ℚ_[ℓ]] (Fin r → ℚ_[ℓ]) :=
  (LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ S.hintEquiv).trans
    (TensorProduct.piScalarRight ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] (Fin r))

include S in
theorem finiteDimensional : FiniteDimensional ℚ_[ℓ] (Hrat ℓ X i) :=
  LinearEquiv.finiteDimensional S.hratEquiv.symm

include S in
theorem finrank_eq : Module.finrank ℚ_[ℓ] (Hrat ℓ X i) = r := by
  rw [LinearEquiv.finrank_eq S.hratEquiv, Module.finrank_fin_fun]

def ActsBy (g : X ⟶ X) (A : Matrix (Fin r) (Fin r) ℤ_[ℓ]) : Prop :=
  ∀ ν (x : Hfin ℓ X ν i), S.e ν (pullbackFin ℓ g ν i x) =
    (A.map (PadicInt.toZModPow (ν + 1))).mulVec (S.e ν x)

variable {S}

lemma hintEquiv_pullbackInt {g : X ⟶ X} {A : Matrix (Fin r) (Fin r) ℤ_[ℓ]} (hA : S.ActsBy g A)
    (x : Hint ℓ X i) : S.hintEquiv (pullbackInt ℓ g i x) = A.mulVec (S.hintEquiv x) := by
  funext j
  refine padicLimit_unique _ _ _ fun ν ↦ ?_
  change PadicInt.toZModPow (ν + 1) ((A.mulVec (S.hintEquiv x)) j) =
    S.e ν (pullbackFin ℓ g ν i (x.1 ν)) j
  rw [hA, RingHom.map_mulVec]
  have hv : (⇑(PadicInt.toZModPow (ν + 1)) ∘ S.hintEquiv x) = S.e ν (x.1 ν) :=
    funext fun j' ↦ S.hintEquiv_apply x j' ν
  rw [hv]

lemma piScalarRight_baseChange_mulVecLin (A : Matrix (Fin r) (Fin r) ℤ_[ℓ])
    (t : TensorProduct ℤ_[ℓ] ℚ_[ℓ] (Fin r → ℤ_[ℓ])) :
    TensorProduct.piScalarRight ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] (Fin r) (A.mulVecLin.baseChange ℚ_[ℓ] t) =
      (A.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])).mulVec
        (TensorProduct.piScalarRight ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] (Fin r) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul q v =>
    rw [LinearMap.baseChange_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      TensorProduct.piScalarRightHom_tmul]
    funext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Algebra.smul_def, map_sum, map_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mulVec_add]

lemma hratEquiv_pullbackRat {g : X ⟶ X} {A : Matrix (Fin r) (Fin r) ℤ_[ℓ]} (hA : S.ActsBy g A)
    (y : Hrat ℓ X i) :
    S.hratEquiv (pullbackRat ℓ g i y) = (A.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])).mulVec (S.hratEquiv y) := by
  have h : (S.hintEquiv.toLinearMap ∘ₗ pullbackInt ℓ g i) = A.mulVecLin ∘ₗ S.hintEquiv.toLinearMap :=
    LinearMap.ext fun x ↦ hintEquiv_pullbackInt hA x
  have h2 : (LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ S.hintEquiv) (pullbackRat ℓ g i y) =
      A.mulVecLin.baseChange ℚ_[ℓ] ((LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ S.hintEquiv) y) := by
    have := congr_arg (fun f ↦ (f.baseChange ℚ_[ℓ]) y) h
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply] at this
    exact this
  change TensorProduct.piScalarRight ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] (Fin r)
      ((LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ S.hintEquiv) (pullbackRat ℓ g i y)) = _
  rw [h2, piScalarRight_baseChange_mulVecLin]
  rfl

theorem trace_pow_pullbackRat {g : X ⟶ X} {A : Matrix (Fin r) (Fin r) ℤ_[ℓ]} (hA : S.ActsBy g A)
    (m : ℕ) : LinearMap.trace ℚ_[ℓ] (Hrat ℓ X i) (pullbackRat ℓ g i ^ m) =
      Matrix.trace ((A.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) ^ m) := by
  have hconj : pullbackRat ℓ g i =
      S.hratEquiv.symm.conj (Matrix.toLin' (A.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]))) := by
    ext y
    apply S.hratEquiv.injective
    simp [LinearEquiv.conj_apply, hratEquiv_pullbackRat hA, Matrix.toLin'_apply]
  have hpow : ∀ (f : Module.End ℚ_[ℓ] (Fin r → ℚ_[ℓ])) (k : ℕ),
      (S.hratEquiv.symm.conj f) ^ k = S.hratEquiv.symm.conj (f ^ k) := by
    intro f k
    induction k with
    | zero => ext; simp [LinearEquiv.conj_apply]
    | succ k ih => rw [pow_succ, ih, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearEquiv.conj_comp]
  rw [hconj, hpow, LinearMap.trace_conj', ← Matrix.toLin'_pow, Matrix.trace_toLin'_eq]

end FreeSystem

end WeilConjectures.Etale


