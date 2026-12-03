-- Prove2me | Definitions.hex_21.hex_9a.Def_HodgeComputerFPT_GriffithsSurj_OpenHelper
-- name    : HodgeComputerFPT_GriffithsSurj_OpenHelper
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:46:38.850866+00:00
-- url     : https://prove2.me/theorems/219a404b-06b9-558f-b65c-e22889d9b14b
-- title:
--   HodgeComputer definitions: GriffithsSurj OpenHelper
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GriffithsSurj_OpenHelper` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGriffithsSurj.lean

import Definitions.hex_33.hex_b8.Def_HodgeComputerFPT_GriffithsSurj_OpenChain
import Definitions.hex_8e.hex_cf.Def_HodgeComputerFormal_CechDeRham_LocalAPI

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section OpenHelperSec

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

omit [CharZero K] in
lemma secPullback_comp {X Y Z : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens} (hUV : U ≤ f ⁻¹ᵁ V) (hVW : V ≤ g ⁻¹ᵁ W) :
    (secPullback hf hUV).comp (secPullback hg hVW) =
      secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (hUV.trans (Scheme.Hom.preimage_mono f hVW)) := by
  ext x
  have h : g.appLE W V hVW ≫ f.appLE V U hUV =
      (f ≫ g).appLE W U (hUV.trans (Scheme.Hom.preimage_mono f hVW)) :=
    Scheme.Hom.appLE_comp_appLE f g W V U hVW hUV
  exact congrArg (fun φ : Γ(Z, W) ⟶ Γ(X, U) => φ.hom x) h

omit [CharZero K] in
lemma secRes_comp_secPullback {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : X.Opens} {V : Y.Opens} (hU : U' ≤ U) (hUV : U ≤ f ⁻¹ᵁ V) :
    (secRes sX hU).comp (secPullback hf hUV) = secPullback hf (hU.trans hUV) := by
  ext x
  change (f.appLE V U hUV ≫ X.presheaf.map (homOfLE hU).op).hom x =
    (f.appLE V U' (hU.trans hUV)).hom x
  rw [Scheme.Hom.appLE_map]

omit [CharZero K] in
lemma secPullback_comp_secRes {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : X.Opens} {V V' : Y.Opens} (hV : V' ≤ V) (hUV : U ≤ f ⁻¹ᵁ V') :
    (secPullback hf hUV).comp (secRes sY hV) =
      secPullback hf (hUV.trans (Scheme.Hom.preimage_mono f hV)) := by
  ext x
  change (Y.presheaf.map (homOfLE hV).op ≫ f.appLE V' U hUV).hom x =
    (f.appLE V U (hUV.trans (Scheme.Hom.preimage_mono f hV))).hom x
  rw [Scheme.Hom.map_appLE]

omit [CharZero K] in
lemma secPullback_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : X.Opens) (hle : U ≤ 𝟙 X ⁻¹ᵁ U) :
    secPullback (f := 𝟙 X) (Category.id_comp sX) hle = AlgHom.id K (Sec sX U) := by
  ext x
  have hhom : (homOfLE hle : U ⟶ U) = 𝟙 U := Subsingleton.elim _ _
  change (𝟙 Γ(X, U) ≫ X.presheaf.map (homOfLE hle : U ⟶ U).op).hom x = x
  rw [hhom, op_id, X.presheaf.map_id, Category.id_comp]; rfl

omit [CharZero K] in
lemma deRhamAlgMap_square {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f₁ : B →ₐ[K] D) (f₂ : A →ₐ[K] B) (g₁ : C →ₐ[K] D) (g₂ : A →ₐ[K] C)
    (h : f₁.comp f₂ = g₁.comp g₂) (x : DeRhamAlg K A) :
    deRhamAlgMap f₁ (deRhamAlgMap f₂ x) = deRhamAlgMap g₁ (deRhamAlgMap g₂ x) := by
  change ((deRhamAlgMap f₁).comp (deRhamAlgMap f₂)) x = ((deRhamAlgMap g₁).comp (deRhamAlgMap g₂)) x
  rw [← deRhamAlgMap_comp, ← deRhamAlgMap_comp, h]

omit [CharZero K] in
lemma deRhamAlgMap_smul_alg {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (a : A) (x : DeRhamAlg K A) :
    deRhamAlgMap f (a • x) = f a • deRhamAlgMap f x := by
  rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def]

omit [CharZero K] in
lemma deRhamAlgMap_u_smul_comm {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {hA : A} {hB : B}
    (φ : CubicExt hA →ₐ[K] CubicExt hB) (f : A →ₐ[K] B)
    (hu : φ (CubicExt.uElem (h := hA)) = CubicExt.uElem (h := hB))
    (hcomp : φ.comp (CubicExt.ofBase (K := K) (h := hA)) =
      (CubicExt.ofBase (K := K) (h := hB)).comp f)
    (x : DeRhamAlg K A) :
    deRhamAlgMap φ (CubicExt.uElem (h := hA) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hA)) x) =
      CubicExt.uElem (h := hB) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hB)) (deRhamAlgMap f x) := by
  rw [deRhamAlgMap_smul_alg, hu]
  exact congrArg (CubicExt.uElem (h := hB) • ·)
    (deRhamAlgMap_square φ (CubicExt.ofBase (K := K) (h := hA))
      (CubicExt.ofBase (K := K) (h := hB)) f hcomp x)

omit [CharZero K] in
lemma deRhamMap_square {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f₁ : B →ₐ[K] D) (f₂ : A →ₐ[K] B) (g₁ : C →ₐ[K] D) (g₂ : A →ₐ[K] C)
    (h : f₁.comp f₂ = g₁.comp g₂) (p : ℕ) (x : deRhamModule K A p) :
    deRhamMap f₁ p (deRhamMap f₂ p x) = deRhamMap g₁ p (deRhamMap g₂ p x) :=
  Subtype.ext (deRhamAlgMap_square f₁ f₂ g₁ g₂ h x.1)

omit [CharZero K] in
lemma interiorContraction_deRhamAlgMap_of_eq {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (φA : KaehlerDifferential K A →ₗ[A] A) (φB : KaehlerDifferential K B →ₗ[B] B)
    (hφ : ∀ η : KaehlerDifferential K A, φB (kaehlerMap f η) = f (φA η))
    (x : DeRhamAlg K A) :
    interiorContraction φB (deRhamAlgMap f x) = deRhamAlgMap f (interiorContraction φA x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap, interiorContraction_algebraMap, map_zero]
  | ι η =>
    rw [deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι, deRhamAlgMap_algebraMap, hφ η]
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul u v hu hv =>
    rw [map_mul, interiorContraction_mul, interiorContraction_mul,
        map_add, map_mul, map_mul, deRhamAlgMap_parity, hu, hv]

omit [CharZero K] in
lemma lieDeriv_deRhamAlgMap_of_eq {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (φA : KaehlerDifferential K A →ₗ[A] A) (φB : KaehlerDifferential K B →ₗ[B] B)
    (hφ : ∀ η : KaehlerDifferential K A, φB (kaehlerMap f η) = f (φA η))
    (x : DeRhamAlg K A) :
    lieDeriv φB (deRhamAlgMap f x) = deRhamAlgMap f (lieDeriv φA x) := by
  rw [lieDeriv_apply, lieDeriv_apply, map_add, ← deRhamAlgMap_totalDiff,
      interiorContraction_deRhamAlgMap_of_eq f φA φB hφ,
      interiorContraction_deRhamAlgMap_of_eq f φA φB hφ, deRhamAlgMap_totalDiff]

omit [CharZero K] in
lemma interiorContraction_lieDeriv_deRhamAlgMap_zero {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (j : A →ₐ[K] B)
    (φB : KaehlerDifferential K B →ₗ[B] B)
    (hD : ∀ a : A, φB (KaehlerDifferential.D K B (j a)) = 0)
    (y : DeRhamAlg K A) :
    interiorContraction φB (deRhamAlgMap j y) = 0 ∧ lieDeriv φB (deRhamAlgMap j y) = 0 := by
  have hcontr0 : ∀ z : DeRhamAlg K A, interiorContraction φB (deRhamAlgMap j z) = 0 := by
    intro z
    induction z using ExteriorAlgebra.induction with
    | algebraMap a => rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap]
    | ι η =>
      rw [deRhamAlgMap_ι, interiorContraction_ι]
      have hη0 : φB (kaehlerMap j η) = 0 := by
        let _ : Algebra A B := j.toRingHom.toAlgebra
        let f : KaehlerDifferential K A →ₗ[A] B :=
          { toFun := fun w => φB (kaehlerMap j w)
            map_add' := fun u v => by rw [map_add, map_add]
            map_smul' := fun a w => by
              rw [kaehlerMap_smul, map_smul]; rfl }
        have hfD : ∀ a : A, f (KaehlerDifferential.D K A a) = 0 := fun a => by
          change φB (kaehlerMap j (KaehlerDifferential.D K A a)) = 0
          rw [kaehlerMap_D, hD a]
        have hspan : η ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        refine Submodule.span_induction (p := fun w _ => f w = 0) ?_ ?_ ?_ ?_ hspan
        · rintro _ ⟨a, rfl⟩; exact hfD a
        · exact map_zero f
        · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
        · intro a u _ hu; rw [map_smul, hu, smul_zero]
      rw [hη0, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | mul u v hu hv => rw [map_mul, interiorContraction_mul, hu, hv, zero_mul, mul_zero, add_zero]
  refine ⟨hcontr0 y, ?_⟩
  rw [lieDeriv_apply, hcontr0 y, map_zero, add_zero, ← deRhamAlgMap_totalDiff, hcontr0]

omit [CharZero K] in
lemma deRhamAlgMap_u_scale_comm {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {hA : A} {hB : B}
    (φ : CubicExt hA →ₐ[K] CubicExt hB) (f : A →ₐ[K] B) (s : B)
    (hu : φ (CubicExt.uElem (h := hA)) = CubicExt.uElem (h := hB) * CubicExt.ofBase (K := K) (h := hB) s)
    (hcomp : φ.comp (CubicExt.ofBase (K := K) (h := hA)) =
      (CubicExt.ofBase (K := K) (h := hB)).comp f)
    (x : DeRhamAlg K A) :
    deRhamAlgMap φ (CubicExt.uElem (h := hA) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hA)) x) =
      CubicExt.uElem (h := hB) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hB)) (s • deRhamAlgMap f x) := by
  rw [deRhamAlgMap_smul_alg, hu,
      deRhamAlgMap_square φ (CubicExt.ofBase (K := K) (h := hA)) (CubicExt.ofBase (K := K) (h := hB)) f hcomp x,
      deRhamAlgMap_smul_alg, smul_smul]

omit [CharZero K] in
lemma deRhamAlgMap_u_cancel_smul {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {hA : A} {hB : B}
    (φ : CubicExt hA →ₐ[K] CubicExt hB) (f : A →ₐ[K] B) (t : B)
    (hu : φ (CubicExt.uElem (h := hA)) * CubicExt.ofBase (K := K) (h := hB) t = CubicExt.uElem (h := hB))
    (hcomp : φ.comp (CubicExt.ofBase (K := K) (h := hA)) =
      (CubicExt.ofBase (K := K) (h := hB)).comp f)
    (x : DeRhamAlg K A) (y : DeRhamAlg K B) (hxy : deRhamAlgMap f x = t • y) :
    deRhamAlgMap φ (CubicExt.uElem (h := hA) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hA)) x) =
      CubicExt.uElem (h := hB) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hB)) y := by
  rw [deRhamAlgMap_smul_alg,
      deRhamAlgMap_square φ (CubicExt.ofBase (K := K) (h := hA)) (CubicExt.ofBase (K := K) (h := hB)) f hcomp x,
      hxy, deRhamAlgMap_smul_alg, smul_smul, hu]

def cubicExtMapOfEq {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {hA : A} {hB : B}
    (f : A →ₐ[K] B) (hf : f hA = hB) : CubicExt hA →ₐ[K] CubicExt hB where
  toFun x := ⟨f x.p0, f x.p1, f x.p2⟩
  map_one' := by apply CubicExt.ext <;> simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
  map_zero' := by apply CubicExt.ext <;> simp [CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2]
  map_add' x y := by apply CubicExt.ext <;> simp [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2]
  commutes' c := by
    apply CubicExt.ext
    · exact f.commutes c
    · exact map_zero f
    · exact map_zero f
  map_mul' x y := by
    apply CubicExt.ext <;> simp [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, hf]

omit [CharZero K] in
lemma ofBaseGraded_mul_eq (P Q R : Poly4 K) (h : P = Q * R) :
    ofBaseGraded K H P = ofBaseGraded K H Q * ofBaseGraded K H R :=
  (congrArg (ofBaseGraded K H) h).trans (map_mul (ofBaseGraded K H) Q R)

lemma smul_sq_cancel_module {R : Type u} {M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {a b : R} (hab : a * b = 1) {x y : M} (h : a ^ 2 • x = a ^ 2 • y) : x = y := by
  have h2 := congrArg (b ^ 2 • ·) h
  simpa only [smul_smul, ← mul_pow, mul_comm b a, hab, one_pow, one_smul] using h2

lemma smul_pow_cancel_zero {R : Type u} {M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {a b : R} (hab : a * b = 1) (k : ℕ) {x : M} (h : b ^ k • x = 0) : x = 0 := by
  have h2 := congrArg (a ^ k • ·) h
  simpa only [smul_zero, smul_smul, ← mul_pow, hab, one_pow, one_smul] using h2

lemma exterior_iota_mul_step {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (ξ x0 : R) (dxi dx0 Y EY : ExteriorAlgebra R M)
    (hsq : dxi * dxi = 0) (hac : dx0 * dxi = -(dxi * dx0)) :
    (dx0 - (x0 * ξ) • dxi) * (Y - (ξ • dxi) * EY) =
      dx0 * Y - (ξ • dxi) * (x0 • Y - dx0 * EY) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc,
    hsq, smul_zero, sub_zero, hac, neg_mul, smul_neg, mul_comm x0 ξ]
  abel

omit [CharZero K] in
lemma deRhamMap_algEquiv_injective {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) :
    Function.Injective (deRhamMap e.toAlgHom p) := by
  refine Function.LeftInverse.injective (g := deRhamMap e.symm.toAlgHom p) fun z => ?_
  rw [← LinearMap.comp_apply, ← deRhamMap_comp]
  have hid : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A := by
    apply AlgHom.ext; intro a; exact e.symm_apply_apply a
  rw [hid, deRhamMap_id, LinearMap.id_apply]

omit [CharZero K] in
lemma deRhamMap_algEquiv_symm_apply {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) (z : deRhamModule K A p) :
    deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p z) = z := by
  rw [← LinearMap.comp_apply, ← deRhamMap_comp]
  have hid : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K A := by
    apply AlgHom.ext; intro a; exact e.symm_apply_apply a
  rw [hid, deRhamMap_id, LinearMap.id_apply]

omit [CharZero K] in
lemma deRhamAlgMap_comp_apply_eq {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (g : A →ₐ[K] B) (h : A →ₐ[K] C) (heq : f.comp g = h) (x : DeRhamAlg K A) :
    deRhamAlgMap f (deRhamAlgMap g x) = deRhamAlgMap h x := by
  change ((deRhamAlgMap f).comp (deRhamAlgMap g)) x = deRhamAlgMap h x
  rw [← deRhamAlgMap_comp, heq]

omit [CharZero K] in
lemma deRhamMap_comp_apply_eq {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (g : A →ₐ[K] B) (h : A →ₐ[K] C) (heq : f.comp g = h) (p : ℕ) (x : deRhamModule K A p) :
    deRhamMap f p (deRhamMap g p x) = deRhamMap h p x :=
  Subtype.ext (deRhamAlgMap_comp_apply_eq f g h heq x.1)

lemma etale_twisted_scale_inj {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {hA : A} {hB : B} (hhA : IsUnit hA) (hhB : IsUnit hB)
    (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ)
    (φ : CubicExt hA →ₐ[K] CubicExt hB) (f : A →ₐ[K] B) (s t : B)
    (hst : s * t = 1)
    (hu : φ (CubicExt.uElem (h := hA)) = CubicExt.uElem (h := hB) * CubicExt.ofBase (K := K) (h := hB) (s ^ 2))
    (hcomp : φ.comp (CubicExt.ofBase (K := K) (h := hA)) = (CubicExt.ofBase (K := K) (h := hB)).comp f)
    (hf_inj : Function.Injective (deRhamMap f p))
    (y₁ y₂ : deRhamModule K A p)
    (heq : deRhamMap φ p (etale_twisted_equiv hhA ζ hζ p y₁).1 =
      deRhamMap φ p (etale_twisted_equiv hhA ζ hζ p y₂).1) :
    y₁ = y₂ := by
  have hL : ∀ y : deRhamModule K A p,
      (deRhamMap φ p (etale_twisted_equiv hhA ζ hζ p y).1).1 =
        (etale_twisted_equiv hhB ζ hζ p (s ^ 2 • deRhamMap f p y)).1.1 :=
    fun y => deRhamAlgMap_u_scale_comm φ f (s ^ 2) hu hcomp y.1
  have h1 : s ^ 2 • deRhamMap f p y₁ = s ^ 2 • deRhamMap f p y₂ :=
    (etale_twisted_equiv hhB ζ hζ p).injective (Subtype.ext (Subtype.ext
      ((hL y₁).symm.trans ((congrArg Subtype.val heq).trans (hL y₂)))))
  exact hf_inj (smul_sq_cancel_module hst h1)

omit [CharZero K] in
lemma deRhamMap_three_square {A B C D E : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D] [Algebra K E]
    (f1 : C →ₐ[K] D) (f2 : B →ₐ[K] C) (f3 : A →ₐ[K] B)
    (g1 : E →ₐ[K] D) (g2 : A →ₐ[K] E)
    (hsq : f1.comp (f2.comp f3) = g1.comp g2) (p : ℕ) (x : deRhamModule K A p) :
    deRhamMap f1 p (deRhamMap f2 p (deRhamMap f3 p x)) =
      deRhamMap g1 p (deRhamMap g2 p x) := by
  rw [deRhamMap_comp_apply_eq f2 f3 (f2.comp f3) rfl p x,
      deRhamMap_square f1 (f2.comp f3) g1 g2 hsq p x]

omit [CharZero K] in
lemma deRhamMap_four_square {A B C D E F : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E] [CommRing F]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D] [Algebra K E] [Algebra K F]
    (f1 : D →ₐ[K] E) (f2 : C →ₐ[K] D) (f3 : B →ₐ[K] C) (f4 : A →ₐ[K] B)
    (g1 : F →ₐ[K] E) (g2 : A →ₐ[K] F)
    (hsq : f1.comp ((f2.comp f3).comp f4) = g1.comp g2) (p : ℕ) (x : deRhamModule K A p) :
    deRhamMap f1 p (deRhamMap f2 p (deRhamMap f3 p (deRhamMap f4 p x))) =
      deRhamMap g1 p (deRhamMap g2 p x) := by
  rw [deRhamMap_comp_apply_eq f2 f3 (f2.comp f3) rfl p,
      deRhamMap_comp_apply_eq (f2.comp f3) f4 ((f2.comp f3).comp f4) rfl p x,
      deRhamMap_square f1 ((f2.comp f3).comp f4) g1 g2 hsq p x]

omit [CharZero K] in
lemma deRhamAlgMap_hside_chain {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    {hA : A} {hC : C} {hD : D}
    (φ : CubicExt hA →ₐ[K] CubicExt hC) (ψ : CubicExt hC →ₐ[K] CubicExt hD)
    (fAC : A →ₐ[K] C) (fCD : C →ₐ[K] D) (fBD : B →ₐ[K] D) (fBC : B →ₐ[K] C)
    (t : C)
    (hu1 : φ (CubicExt.uElem (h := hA)) * CubicExt.ofBase (K := K) (h := hC) t = CubicExt.uElem (h := hC))
    (hcomp1 : φ.comp (CubicExt.ofBase (K := K) (h := hA)) = (CubicExt.ofBase (K := K) (h := hC)).comp fAC)
    (hu2 : ψ (CubicExt.uElem (h := hC)) = CubicExt.uElem (h := hD))
    (hcomp2 : ψ.comp (CubicExt.ofBase (K := K) (h := hC)) = (CubicExt.ofBase (K := K) (h := hD)).comp fCD)
    (hlr : fCD.comp fBC = fBD)
    (xA : DeRhamAlg K A) (xB : DeRhamAlg K B)
    (hscale : deRhamAlgMap fAC xA = t • deRhamAlgMap fBC xB) :
    deRhamAlgMap ψ (deRhamAlgMap φ (CubicExt.uElem (h := hA) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hA)) xA)) =
      CubicExt.uElem (h := hD) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hD)) (deRhamAlgMap fBD xB) := by
  rw [deRhamAlgMap_u_cancel_smul φ fAC t hu1 hcomp1 xA (deRhamAlgMap fBC xB) hscale,
      deRhamAlgMap_u_smul_comm ψ fCD hu2 hcomp2,
      deRhamAlgMap_comp_apply_eq fCD fBC fBD hlr]

omit [CharZero K] in
lemma eigenIncl_mapH_eigenChainMap {C D : KComplex K}
    (ωC : KChainMap C C) (ωD : KChainMap D D)
    (f : KChainMap C D) (hcomm : ωD.comp f = f.comp ωC) (ζ : K) (n : ℤ)
    (x : (eigenComplex C ωC ζ).H n) :
    (eigenIncl D ωD ζ).mapH n ((eigenChainMap f hcomm ζ).mapH n x) =
      f.mapH n ((eigenIncl C ωC ζ).mapH n x) := by
  have heq : (eigenIncl D ωD ζ).comp (eigenChainMap f hcomm ζ) = f.comp (eigenIncl C ωC ζ) :=
    KChainMap.ext fun _ => LinearMap.ext fun _ => rfl
  have h1 := LinearMap.congr_fun (KChainMap.mapH_comp (eigenIncl D ωD ζ) (eigenChainMap f hcomm ζ) n) x
  have h2 := LinearMap.congr_fun (KChainMap.mapH_comp f (eigenIncl C ωC ζ) n) x
  have h3 := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) heq) x
  exact h1.symm.trans (h3.trans h2)

omit [CharZero K] in
lemma mapH_comm_of_chain_comm {C D : KComplex K}
    (f : KChainMap C D) (gC : KChainMap C C) (gD : KChainMap D D)
    (heq : f.comp gC = gD.comp f) (n : ℤ) (x : C.H n) :
    f.mapH n (gC.mapH n x) = gD.mapH n (f.mapH n x) := by
  have h1 := LinearMap.congr_fun (KChainMap.mapH_comp f gC n) x
  have h2 := LinearMap.congr_fun (KChainMap.mapH_comp gD f n) x
  have h3 := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) heq) x
  exact h1.symm.trans (h3.trans h2)

omit [CharZero K] in
lemma deRhamMap_mem_eigenSubmodule {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (ωA : A →ₐ[K] A) (ωB : B →ₐ[K] B)
    (hcomm : f.comp ωA = ωB.comp f) (ζ : K) (p : ℕ)
    (z : deRhamModule K A p)
    (hz : z ∈ eigenSubmodule (deRhamComplex K A) (deRhamComplexMap ωA) ζ (Int.ofNat p)) :
    deRhamMap f p z ∈ eigenSubmodule (deRhamComplex K B) (deRhamComplexMap ωB) ζ (Int.ofNat p) := by
  refine (mem_eigenSubmodule_iff (deRhamComplex K B) (deRhamComplexMap ωB) ζ (Int.ofNat p) _).mpr ?_
  have h1 : deRhamMap ωA p z = ζ • z :=
    (mem_eigenSubmodule_iff (deRhamComplex K A) (deRhamComplexMap ωA) ζ (Int.ofNat p) z).mp hz
  change deRhamMap ωB p (deRhamMap f p z) = ζ • deRhamMap f p z
  rw [deRhamMap_square ωB f f ωA hcomm.symm p z, h1, map_smul]

omit [CharZero K] in
lemma deRhamMap_comp2_mem_eigenSubmodule {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
    (f1 : B →ₐ[K] C) (f2 : A →ₐ[K] B) (ωA : A →ₐ[K] A) (ωC : C →ₐ[K] C)
    (hcomm : (f1.comp f2).comp ωA = ωC.comp (f1.comp f2)) (ζ : K) (p : ℕ)
    (z : deRhamModule K A p)
    (hz : z ∈ eigenSubmodule (deRhamComplex K A) (deRhamComplexMap ωA) ζ (Int.ofNat p)) :
    deRhamMap f1 p (deRhamMap f2 p z) ∈
      eigenSubmodule (deRhamComplex K C) (deRhamComplexMap ωC) ζ (Int.ofNat p) := by
  rw [deRhamMap_comp_apply_eq f1 f2 (f1.comp f2) rfl p z]
  exact deRhamMap_mem_eigenSubmodule (f1.comp f2) ωA ωC hcomm ζ p z hz

omit [CharZero K] in
lemma deRhamMap_comp3_mem_eigenSubmodule {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f1 : C →ₐ[K] D) (f2 : B →ₐ[K] C) (f3 : A →ₐ[K] B)
    (ωA : A →ₐ[K] A) (ωD : D →ₐ[K] D)
    (hcomm : (f1.comp (f2.comp f3)).comp ωA = ωD.comp (f1.comp (f2.comp f3)))
    (ζ : K) (p : ℕ) (z : deRhamModule K A p)
    (hz : z ∈ eigenSubmodule (deRhamComplex K A) (deRhamComplexMap ωA) ζ (Int.ofNat p)) :
    deRhamMap f1 p (deRhamMap f2 p (deRhamMap f3 p z)) ∈
      eigenSubmodule (deRhamComplex K D) (deRhamComplexMap ωD) ζ (Int.ofNat p) := by
  rw [deRhamMap_comp_apply_eq f2 f3 (f2.comp f3) rfl p z,
      deRhamMap_comp_apply_eq f1 (f2.comp f3) (f1.comp (f2.comp f3)) rfl p z]
  exact deRhamMap_mem_eigenSubmodule (f1.comp (f2.comp f3)) ωA ωD hcomm ζ p z hz

omit [CharZero K] in
lemma secPullback_comm_of_hom_comm {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f g : X ⟶ X} (hf : f ≫ sX = sX) (hg : g ≫ sX = sX) (hcomm : f ≫ g = g ≫ f)
    {U : X.Opens} (hfU : U ≤ f ⁻¹ᵁ U) (hgU : U ≤ g ⁻¹ᵁ U) :
    (secPullback hf hfU).comp (secPullback hg hgU) =
      (secPullback hg hgU).comp (secPullback hf hfU) := by
  rw [secPullback_comp hf hg hfU hgU, secPullback_comp hg hf hgU hfU]
  have hcongr : ∀ {g₁ g₂ : X ⟶ X} (heq : g₁ = g₂) (h1 : g₁ ≫ sX = sX) (h2 : g₂ ≫ sX = sX)
      (hu1 : U ≤ g₁ ⁻¹ᵁ U) (hu2 : U ≤ g₂ ⁻¹ᵁ U),
      secPullback h1 hu1 = secPullback h2 hu2 := by
    intro g₁ g₂ heq; subst heq; intro _ _ _ _; rfl
  exact hcongr hcomm _ _ _ _

omit [CharZero K] in
lemma secPullback_pow_three_eq_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ X} (hf : f ≫ sX = sX) (hf3 : f ≫ f ≫ f = 𝟙 X)
    {U : X.Opens} (hle : U ≤ f ⁻¹ᵁ U) :
    (secPullback hf hle).comp ((secPullback hf hle).comp (secPullback hf hle)) =
      AlgHom.id K (Sec sX U) := by
  rw [secPullback_comp hf hf hle hle, secPullback_comp hf _ hle _]
  have hcongr : ∀ {g₁ g₂ : X ⟶ X} (hg : g₁ = g₂) (h1 : g₁ ≫ sX = sX) (h2 : g₂ ≫ sX = sX)
      (hu1 : U ≤ g₁ ⁻¹ᵁ U) (hu2 : U ≤ g₂ ⁻¹ᵁ U),
      secPullback h1 hu1 = secPullback h2 hu2 := by
    intro g₁ g₂ hg; subst hg; intro _ _ _ _; rfl
  exact (hcongr hf3 _ (Category.id_comp sX) _ (le_refl U)).trans (secPullback_id U (le_refl U))

omit [CharZero K] in
lemma deRhamComplexMap_comm_of_algHom_comm {A : Type u} [CommRing A] [Algebra K A]
    (f g : A →ₐ[K] A) (h : f.comp g = g.comp f) :
    (deRhamComplexMap g).comp (deRhamComplexMap f) =
      (deRhamComplexMap f).comp (deRhamComplexMap g) := by
  apply KChainMap.ext; intro m; cases m with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat p =>
    change (deRhamMap g p).comp (deRhamMap f p) = (deRhamMap f p).comp (deRhamMap g p)
    rw [← deRhamMap_comp, ← deRhamMap_comp, h]

omit [CharZero K] in
lemma deRhamComplexMap_pow_three_eq_id {A : Type u} [CommRing A] [Algebra K A]
    (f : A →ₐ[K] A) (h : f.comp (f.comp f) = AlgHom.id K A) :
    (deRhamComplexMap f).comp ((deRhamComplexMap f).comp (deRhamComplexMap f)) =
      KChainMap.id (deRhamComplex K A) := by
  apply KChainMap.ext; intro m; cases m with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat p =>
    change (deRhamMap f p).comp ((deRhamMap f p).comp (deRhamMap f p)) = LinearMap.id
    rw [← deRhamMap_comp, ← deRhamMap_comp, h, deRhamMap_id]

lemma openTH_W_aff (hH : H.IsHomogeneous 6) : IsAffineOpen (openTH hH) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  rw [openTH_eq_basicOpen hH]
  exact Proj.isAffineOpen_basicOpen (cyclicGrading K H) (ofBaseGraded K H H)
    ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) (by omega)

def openTH_V (hH : H.IsHomogeneous 6) (i : Fin 4) : (CyclicThreefold K H hH).Opens :=
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H))

lemma openTH_V_aff (hH : H.IsHomogeneous 6) (i : Fin 4) : IsAffineOpen (openTH_V hH i) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  exact Proj.isAffineOpen_basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i * H))
    ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) (mem_P3Grad_of_isHomog K hH))) (by omega)

lemma openTH_V_le (hH : H.IsHomogeneous 6) (i : Fin 4) : openTH_V hH i ≤ openTH hH := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  rw [openTH_eq_basicOpen hH]
  exact Proj.basicOpen_mono (cyclicGrading K H) (ofBaseGraded K H H)
    (ofBaseGraded K H (MvPolynomial.X i * H)) ⟨ofBaseGraded K H (MvPolynomial.X i), by rw [← map_mul, mul_comm]⟩

lemma openTH_V_cov (hH : H.IsHomogeneous 6) : ⨆ i : Fin 4, openTH_V hH i = openTH hH := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  apply le_antisymm (iSup_le (openTH_V_le hH))
  intro x hx
  have htop : (piTK K H hH).base x ∈ ⨆ i : Fin 4, p3Open K i := by rw [iSup_p3Open_eq_top K]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp htop
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
  have hxi : x ∈ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i)) := by
    rw [← piTK_preimage_basicOpen K H hH Nat.zero_lt_one (MvPolynomial.X i) (mem_P3Grad_X K i)]
    exact hi
  have hmul : openTH_V hH i = Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i)) ⊓ openTH hH := by
    rw [openTH_V, openTH_eq_basicOpen hH, ← Proj.basicOpen_mul, ← map_mul]
  rw [hmul]; exact ⟨hxi, hx⟩

omit [CharZero K] in
lemma openTH_hhu (hH : H.IsHomogeneous 6) (i : Fin 4) :
    IsUnit (hInAway K H hH i H (mem_P3Grad_of_isHomog K hH)) := by
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  let inv : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H) :=
    HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
      1 (MvPolynomial.X i ^ 7) (by
        simpa [one_smul] using SetLike.pow_mem_graded 7 (mem_P3Grad_X K i))
  refine isUnit_iff_exists_inv.mpr ⟨inv, ?_⟩
  apply HomogeneousLocalization.val_injective
  rw [ProjSecAway.val_mul, ProjSecAway.val_one]
  dsimp only [hInAway, inv]
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, pow_one]; ring⟩

omit [CharZero K] in
lemma openTH_isUnit_H_away (H : Poly4 K) (i : Fin 4) :
    IsUnit (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) H) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (MvPolynomial.X i * H))
    (MvPolynomial.X i * H)
  rw [map_mul] at hu; exact isUnit_of_mul_isUnit_right hu

def openTH_locHToXiH (H : Poly4 K) (i : Fin 4) :
    PolyLoc H →ₐ[K] Localization.Away (MvPolynomial.X i * H) where
  toRingHom := IsLocalization.Away.lift H (openTH_isUnit_H_away H i)
  commutes' c := by
    change IsLocalization.Away.lift H (openTH_isUnit_H_away H i)
      (algebraMap (Poly4 K) (PolyLoc H) (MvPolynomial.C c)) = _
    rw [IsLocalization.Away.lift_eq]; rfl

omit [CharZero K] in
lemma openTH_locHToXiH_toPolyLoc (H : Poly4 K) (i : Fin 4) (P : Poly4 K) :
    openTH_locHToXiH H i (toPolyLoc H P) = algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) P :=
  IsLocalization.Away.lift_eq H (openTH_isUnit_H_away H i) P

def openTH_rho (hH : H.IsHomogeneous 6) (i : Fin 4) :
    PolyLoc H →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H) :=
  (locAwayXiGToProjSec K i H (mem_P3Grad_of_isHomog K hH)).comp (openTH_locHToXiH H i)

def openTH_eVi (hH : H.IsHomogeneous 6) (i : Fin 4) :
    CubicExt (hInAway K H hH i H (mem_P3Grad_of_isHomog K hH)) ≃ₐ[K] Sec (sT K H hH) (openTH_V hH i) :=
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  (tkAwayXiGEquivCubicExt K H hH i H (mem_P3Grad_of_isHomog K hH)).trans
    (projBasicOpenSecEquiv (tkZeroEquiv K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) (mem_P3Grad_of_isHomog K hH))) (by omega))

def openTH_xi (H : Poly4 K) (i : Fin 4) : Localization.Away (MvPolynomial.X i * H) :=
  Localization.mk H (⟨MvPolynomial.X i * H, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i * H))

omit [CharZero K] in
lemma openTH_xi_mul (H : Poly4 K) (i : Fin 4) :
    openTH_xi H i * algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) (MvPolynomial.X i) = 1 := by
  rw [← Localization.mk_one_eq_algebraMap]
  dsimp only [openTH_xi]
  rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩

def openTH_iotaCub (hH : H.IsHomogeneous 6) (i : Fin 4) :
    CubicExt (hInAway K H hH i H (mem_P3Grad_of_isHomog K hH)) →ₐ[K]
      CubicExt (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) H) where
  toFun x :=
    ⟨projSecToLocAway K (MvPolynomial.X i * H) x.p0,
     (openTH_xi H i) ^ 2 * projSecToLocAway K (MvPolynomial.X i * H) x.p1,
     (openTH_xi H i) ^ 4 * projSecToLocAway K (MvPolynomial.X i * H) x.p2⟩
  map_one' := by apply CubicExt.ext <;> simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
  map_zero' := by apply CubicExt.ext <;> simp [CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2]
  map_add' x y := by
    apply CubicExt.ext <;> simp [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, mul_add]
  commutes' c := by
    apply CubicExt.ext
    · exact (projSecToLocAway K (MvPolynomial.X i * H)).commutes c
    · change (openTH_xi H i) ^ 2 * projSecToLocAway K (MvPolynomial.X i * H) 0 = 0
      rw [map_zero, mul_zero]
    · change (openTH_xi H i) ^ 4 * projSecToLocAway K (MvPolynomial.X i * H) 0 = 0
      rw [map_zero, mul_zero]
  map_mul' x y := by
    have hval_h : projSecToLocAway K (MvPolynomial.X i * H) (hInAway K H hH i H (mem_P3Grad_of_isHomog K hH)) =
        (openTH_xi H i) ^ 6 * algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) H := by
      change (HomogeneousLocalization.Away.mk (P3Grad K)
        (SetLike.mul_mem_graded (mem_P3Grad_X K i) (mem_P3Grad_of_isHomog K hH)) 6 (H * H ^ 6) _).val = _
      rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap]
      dsimp only [openTH_xi]
      rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, SubmonoidClass.coe_pow, mul_pow]; ring⟩
    apply CubicExt.ext <;>
      simp only [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, map_add, map_sub, map_mul, hval_h] <;> ring

omit [CharZero K] in
lemma cubicExt_decomp {A : Type u} [CommRing A] [Algebra K A] {h : A} (x : CubicExt h) :
    x = CubicExt.ofBase (K := K) x.p0 + CubicExt.ofBase (K := K) x.p1 * CubicExt.uElem +
      CubicExt.ofBase (K := K) x.p2 * CubicExt.uElem ^ 2 := by
  apply CubicExt.ext <;> simp [CubicExt.ofBase, CubicExt.uElem, pow_two,
    CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]

lemma locAway_mk_mul_pow {R : Type u} [CommRing R] (g : R) (N : ℕ)
    (y : R) (k : ℕ) (hk : k ≤ N) (s : Submonoid.powers g) (hs : (s : R) = g ^ k) :
    (Localization.mk y s : Localization.Away g) * algebraMap R (Localization.Away g) g ^ N =
      algebraMap R (Localization.Away g) (y * g ^ (N - k)) := by
  rw [← map_pow, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_one, hs]
  have hpow : g ^ k * g ^ (N - k) = g ^ N := by rw [← pow_add, Nat.add_sub_of_le hk]
  calc y * g ^ N = y * (g ^ k * g ^ (N - k)) := by rw [hpow]
    _ = g ^ k * (y * g ^ (N - k)) := by ring

omit [CharZero K] in
lemma openTH_hdiag_ring_eq (i : Fin 4) (n : ℕ) (x : CubicExt H) :
    let g := ofBaseGraded K H (MvPolynomial.X i * H)
    ofBaseGraded K H (x.p0 * MvPolynomial.X i ^ n) * g ^ (n + 4 - n) +
      ofBaseGraded K H (x.p1 * MvPolynomial.X i ^ (n + 2)) * (CubicExt.uElem * ofBaseGraded K H (H ^ 2)) *
        g ^ (n + 4 - (n + 2)) +
      ofBaseGraded K H (x.p2 * MvPolynomial.X i ^ (n + 4)) * (CubicExt.uElem * ofBaseGraded K H (H ^ 2)) ^ 2 *
        g ^ (n + 4 - (n + 4)) =
    x * ofBaseGraded K H (MvPolynomial.X i) ^ n * g ^ (n + 4 - n) := by
  intro g
  have hx_decomp : x = ofBaseGraded K H x.p0 + ofBaseGraded K H x.p1 * CubicExt.uElem +
      ofBaseGraded K H x.p2 * CubicExt.uElem ^ 2 := cubicExt_decomp (K := K) x
  have hg_eq : g = ofBaseGraded K H (MvPolynomial.X i) * ofBaseGraded K H H := map_mul _ _ _
  conv_rhs => rw [hx_decomp]
  rw [show n + 4 - n = 4 by omega, show n + 4 - (n + 2) = 2 by omega,
      show n + 4 - (n + 4) = 0 by omega, pow_zero, mul_one, hg_eq]
  simp only [map_mul, map_pow, pow_add]
  have hring : ∀ (R : Type u) [CommRing R] (a0 a1 a2 xi hH' u : R),
      a0 * xi ^ n * (xi * hH') ^ 4 +
        a1 * (xi ^ n * xi ^ 2) * (u * hH' ^ 2) * (xi * hH') ^ 2 +
        a2 * (xi ^ n * xi ^ 4) * (u * hH' ^ 2) ^ 2 =
      (a0 + a1 * u + a2 * u ^ 2) * xi ^ n * (xi * hH') ^ 4 := fun _ _ _ _ _ _ _ _ => by ring
  exact hring (CubicExt H) (ofBaseGraded K H x.p0) (ofBaseGraded K H x.p1) (ofBaseGraded K H x.p2)
    (ofBaseGraded K H (MvPolynomial.X i)) (ofBaseGraded K H H) (CubicExt.uElem (h := H))

lemma openTH_hdiag_pre (hH : H.IsHomogeneous 6) (i : Fin 4) (n : ℕ) (x : CubicExt H)
    (hx : x ∈ cyclicGrading K H (n • 6)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
    let a0 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H) :=
      HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
        n (x.p0 * MvPolynomial.X i ^ n) (by
          have h0 : x.p0 ∈ P3Grad K (n • 6) := hx.1
          have h1 := SetLike.mul_mem_graded h0 (SetLike.pow_mem_graded n (mem_P3Grad_X K i))
          have hdeg : n • 6 + n • 1 = n • (1 + 6) := by simp only [smul_eq_mul]; omega
          rwa [hdeg] at h1)
    let a1 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H) :=
      HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
        n (x.p1 * MvPolynomial.X i ^ (n + 2)) (by
          by_cases hn : 2 ≤ n • 6
          · have h1 := hx.2.1; simp only [hn, ↓reduceIte] at h1
            have hmul := SetLike.mul_mem_graded h1 (SetLike.pow_mem_graded (n + 2) (mem_P3Grad_X K i))
            have hdeg : n • 6 - 2 + (n + 2) • 1 = n • (1 + 6) := by simp only [smul_eq_mul] at hn ⊢; omega
            rwa [hdeg] at hmul
          · have h1 := hx.2.1; simp only [hn, ↓reduceIte] at h1
            rw [h1, zero_mul]; exact zero_mem _)
    let a2 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H) :=
      HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
        n (x.p2 * MvPolynomial.X i ^ (n + 4)) (by
          by_cases hn : 4 ≤ n • 6
          · have h2 := hx.2.2; simp only [hn, ↓reduceIte] at h2
            have hmul := SetLike.mul_mem_graded h2 (SetLike.pow_mem_graded (n + 4) (mem_P3Grad_X K i))
            have hdeg : n • 6 - 4 + (n + 4) • 1 = n • (1 + 6) := by simp only [smul_eq_mul] at hn ⊢; omega
            rwa [hdeg] at hmul
          · have h2 := hx.2.2; simp only [hn, ↓reduceIte] at h2
            rw [h2, zero_mul]; exact zero_mem _)
    tkAwayXiGEquivCubicExt K H hH i H hH6 ⟨a0, a1, a2⟩ =
      projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
        (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _))
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) ((ofBaseGraded K H).map_mem hH6) n x hx) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  intro hH6 a0 a1 a2
  apply HomogeneousLocalization.val_injective
  let g := ofBaseGraded K H (MvPolynomial.X i * H)
  have hL0 : (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
      (MvPolynomial.X i * H) a0).val =
      Localization.mk (ofBaseGraded K H (x.p0 * MvPolynomial.X i ^ n)) (⟨g ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers g) :=
    val_projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6) n (x.p0 * MvPolynomial.X i ^ n) _
  have hL1 : (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
      (MvPolynomial.X i * H) a1).val =
      Localization.mk (ofBaseGraded K H (x.p1 * MvPolynomial.X i ^ (n + 2))) (⟨g ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers g) :=
    val_projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6) n (x.p1 * MvPolynomial.X i ^ (n + 2)) _
  have hL2 : (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
      (MvPolynomial.X i * H) a2).val =
      Localization.mk (ofBaseGraded K H (x.p2 * MvPolynomial.X i ^ (n + 4))) (⟨g ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers g) :=
    val_projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6) n (x.p2 * MvPolynomial.X i ^ (n + 4)) _
  have hR : (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
      (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _))
      (HomogeneousLocalization.Away.mk (cyclicGrading K H) ((ofBaseGraded K H).map_mem hH6) n x hx)).val =
      Localization.mk (x * ofBaseGraded K H (MvPolynomial.X i) ^ n) (⟨g ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers g) :=
    val_projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hH6)
      ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
      (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _)) n x hx
  have hLHS : (tkAwayXiGEquivCubicExt K H hH i H hH6 ⟨a0, a1, a2⟩).val =
      (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * H) a0).val +
      (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * H) a1).val * (uInAway K H hH i H hH6).val +
      (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * H) a2).val * (uInAway K H hH i H hH6).val ^ 2 := by
    change (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * H) a0 +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * H) a1 * uInAway K H hH i H hH6 +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * H) a2 * uInAway K H hH i H hH6 ^ 2).val = _
    rw [ProjSecAway.val_add, ProjSecAway.val_add, ProjSecAway.val_mul, ProjSecAway.val_mul, ProjSecAway.val_pow]
  refine hLHS.trans (Eq.trans ?_ hR.symm)
  rw [hL0, hL1, hL2]
  dsimp only [uInAway]
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul, Localization.mk_mul]
  have hu : IsUnit (algebraMap (CubicExt H) (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
  apply (hu.pow (n + 4)).mul_right_cancel
  rw [add_mul, add_mul,
      locAway_mk_mul_pow g (n + 4) _ n (by omega) _ rfl,
      locAway_mk_mul_pow g (n + 4) _ (n + 2) (by omega) _ (by
        simp only [Submonoid.coe_mul]; change g ^ n * g ^ 2 = g ^ (n + 2); rw [← pow_add]),
      locAway_mk_mul_pow g (n + 4) _ (n + 4) (by omega) _ (by
        simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, ← pow_mul]
        change g ^ n * g ^ 4 = g ^ (n + 4); rw [← pow_add]),
      locAway_mk_mul_pow g (n + 4) _ n (by omega) _ rfl,
      ← map_add, ← map_add]
  exact congrArg (algebraMap (CubicExt H) (Localization.Away g)) (openTH_hdiag_ring_eq i n x)

lemma openTH_hdiag (hH : H.IsHomogeneous 6) (i : Fin 4) :
    (openTH_iotaCub hH i).comp ((openTH_eVi hH i).symm.toAlgHom.comp (secRes (sT K H hH) (openTH_V_le hH i))) =
      (cubicExtMapOfEq (openTH_locHToXiH H i) (openTH_locHToXiH_toPolyLoc H i H)).comp (openTHToCubicLoc hH) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  apply AlgHom.ext; intro s
  obtain ⟨z, rfl⟩ := (openTHAwayEquiv hH).surjective s
  have hres_away : (openTH_eVi hH i).symm (secRes (sT K H hH) (openTH_V_le hH i) (openTHAwayEquiv hH z)) =
      (tkAwayXiGEquivCubicExt K H hH i H hH6).symm
        (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
          (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _)) z) := by
    have hres := projBasicOpenSecEquiv_res (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hH6) (by omega)
      ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
      (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _))
      (Proj.basicOpen_mono (cyclicGrading K H) (ofBaseGraded K H H)
        (ofBaseGraded K H (MvPolynomial.X i * H)) ⟨ofBaseGraded K H (MvPolynomial.X i), by rw [← map_mul, mul_comm]⟩) z
    refine (openTH_eVi hH i).symm_apply_eq.mpr ?_
    have hL : secRes (sT K H hH) (openTH_V_le hH i) (openTHAwayEquiv hH z) =
        secRes (sProj (tkZeroEquiv K H))
          (Proj.basicOpen_mono (cyclicGrading K H) (ofBaseGraded K H H)
            (ofBaseGraded K H (MvPolynomial.X i * H)) ⟨ofBaseGraded K H (MvPolynomial.X i), by rw [← map_mul, mul_comm]⟩)
          (projBasicOpenSecEquiv (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hH6) (by omega) z) :=
      congrArg (fun φ => φ (projBasicOpenSecEquiv (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hH6) (by omega) z))
        (secRes_comp (sProj (tkZeroEquiv K H)) (openTH_V_le hH i) (le_of_eq (openTH_eq_basicOpen hH)))
    have hR : openTH_eVi hH i ((tkAwayXiGEquivCubicExt K H hH i H hH6).symm
        (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
          (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _)) z)) =
        projBasicOpenSecEquiv (tkZeroEquiv K H)
          ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)) (by omega)
          (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_X K i))
            (ofBaseGraded_mul_eq (MvPolynomial.X i * H) H (MvPolynomial.X i) (mul_comm _ _)) z) :=
      congrArg (projBasicOpenSecEquiv (tkZeroEquiv K H)
        ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)) (by omega))
        ((tkAwayXiGEquivCubicExt K H hH i H hH6).apply_symm_apply _)
    exact hL.trans (hres.trans hR.symm)
  change openTH_iotaCub hH i ((openTH_eVi hH i).symm (secRes (sT K H hH) (openTH_V_le hH i) (openTHAwayEquiv hH z))) =
    cubicExtMapOfEq (openTH_locHToXiH H i) (openTH_locHToXiH_toPolyLoc H i H)
      (valToCubicLoc hH ((openTHAwayEquiv hH).symm (openTHAwayEquiv hH z)))
  rw [hres_away]; erw [AlgEquiv.symm_apply_apply]
  obtain ⟨n, x, hx, rfl⟩ := z.mk_surjective (cyclicGrading K H) ((ofBaseGraded K H).map_mem hH6)
  rw [valToCubicLoc_mk, ← openTH_hdiag_pre hH i n x hx, AlgEquiv.symm_apply_apply]
  have hloc_invH : openTH_locHToXiH H i (invH H) =
      Localization.mk (MvPolynomial.X i) (⟨MvPolynomial.X i * H, ⟨1, pow_one _⟩⟩ : Submonoid.powers (MvPolynomial.X i * H)) := by
    apply (openTH_isUnit_H_away H i).mul_right_cancel
    rw [← openTH_locHToXiH_toPolyLoc H i H, ← map_mul, invH_mul_toPolyLoc_H, map_one,
        openTH_locHToXiH_toPolyLoc H i H, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
        ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]⟩
  have hcomp_eq : ∀ (r : ℕ) (P : Poly4 K) (hP : P * MvPolynomial.X i ^ (n + r) ∈ P3Grad K (n • (1 + 6))),
      (openTH_xi H i) ^ r * (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
        n (P * MvPolynomial.X i ^ (n + r)) hP).val =
      openTH_locHToXiH H i ((invH H) ^ n * toPolyLoc H P) := fun r P hP => by
    rw [HomogeneousLocalization.Away.val_mk, map_mul, map_pow, hloc_invH, openTH_locHToXiH_toPolyLoc H i P,
        ← Localization.mk_one_eq_algebraMap]
    dsimp only [openTH_xi]
    rw [Localization.mk_pow, Localization.mk_pow, Localization.mk_mul, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, SubmonoidClass.coe_pow,
      mul_pow, pow_add]
    ring
  apply CubicExt.ext
  · change (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hH6)
        n (x.p0 * MvPolynomial.X i ^ n) _).val = openTH_locHToXiH H i ((invH H) ^ n * toPolyLoc H x.p0)
    have h0 := hcomp_eq 0 x.p0 (by
      have h := hx.1; have h1 := SetLike.mul_mem_graded h (SetLike.pow_mem_graded n (mem_P3Grad_X K i))
      have hdeg : n • 6 + n • 1 = n • (1 + 6) := by simp only [smul_eq_mul]; omega
      rwa [hdeg] at h1)
    simpa using h0
  · exact hcomp_eq 2 x.p1 _
  · exact hcomp_eq 4 x.p2 _

lemma openTH_iotaCub_inj (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (i : Fin 4) (y₁ y₂ : deRhamModule K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * H)) p)
    (heq : deRhamMap (openTH_iotaCub hH i) p (etale_twisted_equiv (openTH_hhu hH i) ζ hζ p y₁).1 =
      deRhamMap (openTH_iotaCub hH i) p (etale_twisted_equiv (openTH_hhu hH i) ζ hζ p y₂).1) :
    y₁ = y₂ :=
  etale_twisted_scale_inj (openTH_hhu hH i) (openTH_isUnit_H_away H i) ζ hζ p
    (openTH_iotaCub hH i) (projSecToLocAway K (MvPolynomial.X i * H))
    (openTH_xi H i) (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) (MvPolynomial.X i))
    (openTH_xi_mul H i)
    (by apply CubicExt.ext <;> simp [openTH_iotaCub, CubicExt.uElem, CubicExt.ofBase,
          CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2])
    (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [openTH_iotaCub, CubicExt.ofBase])
    (deRhamMap_projSecToLocAway_XiG_injective K i H (mem_P3Grad_of_isHomog K hH) p) y₁ y₂ heq

end OpenHelperSec

/-- Internal Prop bundle for `openTH_rho_scale`, `openTH_omega_comm_eVi`, `openTH_hdiag_apply`, and `openZetaToEulerFun_injective`. -/
structure GriffithsOpenInjProp : Prop where
  openTH_iotaCub_u_mul_xi_sq : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hH : H.IsHomogeneous 6) (r : Fin 4),
    openTH_iotaCub hH r CubicExt.uElem *
        CubicExt.ofBase (K := K) (h := algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) H)
          ((algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) (MvPolynomial.X r)) ^ 2) =
      CubicExt.uElem
  openTH_rho_scale : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hH : H.IsHomogeneous 6) (p : ℕ) (i : Fin 4) (α : eulerSub H hH p),
    deRhamMap (projSecToLocAway K (MvPolynomial.X i * H)) p (deRhamMap (openTH_rho hH i) p α.1.1) =
      (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) (MvPolynomial.X i)) ^ 2 •
        deRhamMap (openTH_locHToXiH H i) p α.1.1
  openTH_omega_comm_eVi : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (i : Fin 4),
    (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)).comp (omegaOpenTHAlg hS ζ hζ) =
      (openTH_eVi hS.isHomog i).toAlgHom.comp ((CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp
        ((openTH_eVi hS.isHomog i).symm.toAlgHom.comp (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i))))
  openTH_hdiag_apply : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) (i : Fin 4)
    (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)),
    let ω' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω.1
    deRhamMap (openTH_iotaCub hS.isHomog i) p
      (deRhamMap (openTH_eVi hS.isHomog i).symm.toAlgHom p
        (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω')) =
    deRhamMap (cubicExtMapOfEq (openTH_locHToXiH H i) (openTH_locHToXiH_toPolyLoc H i H)) p
      (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p (openZetaToEulerFun hS ζ hζ p ω).1.1).1
  openZetaToEulerFun_injective : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ),
    Function.Injective (openZetaToEulerFun hS ζ hζ p)

end FptGriffithsSurj


