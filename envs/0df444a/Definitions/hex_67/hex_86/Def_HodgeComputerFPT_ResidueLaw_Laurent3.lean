-- Prove2me | Definitions.hex_67.hex_86.Def_HodgeComputerFPT_ResidueLaw_Laurent3
-- name    : HodgeComputerFPT_ResidueLaw_Laurent3
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:01:17.067161+00:00
-- url     : https://prove2.me/theorems/6786b444-ce4d-5920-ae56-70bf2bd28c23
-- title:
--   HodgeComputer definitions: ResidueLaw Laurent3
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_ResidueLaw_Laurent3` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptResidueLaw.lean

import Definitions.hex_28.hex_d7.Def_HodgeComputerFPT_Cyclic_AlgebraAPI
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy

namespace FptResidueLaw

universe u

section Laurent3Residue

/-- Degree-0 extraction `DeRhamAlg K A →ₐ[A] A` sending `ι ω ↦ 0`. -/
def deRhamAlgToBase {K : Type u} [CommRing K] (A : Type u) [CommRing A] [Algebra K A] :
    DeRhamAlg K A →ₐ[A] A :=
  ExteriorAlgebra.lift A ⟨0, fun _ => by simp⟩

@[simp] lemma deRhamAlgToBase_algebraMap {K : Type u} [CommRing K] (A : Type u) [CommRing A]
    [Algebra K A] (a : A) :
    deRhamAlgToBase (K := K) A (algebraMap A (DeRhamAlg K A) a) = a :=
  AlgHom.commutes (deRhamAlgToBase (K := K) A) a

@[simp] lemma deRhamAlgToBase_ι {K : Type u} [CommRing K] (A : Type u) [CommRing A]
    [Algebra K A] (ω : KaehlerDifferential K A) :
    deRhamAlgToBase (K := K) A (ExteriorAlgebra.ι A ω) = 0 :=
  ExteriorAlgebra.lift_ι_apply A (0 : KaehlerDifferential K A →ₗ[A] A) (fun _ => by simp) ω

/-- Standard volume 3-form `b 0 ∧ b 1 ∧ b 2 ∈ Ω³_{A/K}` attached to a `Fin 3`-basis `b` of `Ω¹_{A/K}`. -/
def vol3 {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 3) A (KaehlerDifferential K A)) : deRhamModule K A 3 :=
  ⟨ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 2), by
    have h : ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 2) =
        ExteriorAlgebra.ιMulti A 3 b := by
      simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ← mul_assoc]
    rw [h]
    exact ExteriorAlgebra.ιMulti_range A 3 ⟨(b : Fin 3 → KaehlerDifferential K A), rfl⟩⟩

/-- Coordinate extraction `Ω³_{A/K} →ₗ[A] A` with respect to a `Fin 3`-basis `b` of `Ω¹_{A/K}`,
defined by iterated interior contraction `ι_{e₂} ∘ ι_{e₁} ∘ ι_{e₀}`! -/
def topCoord3 {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 3) A (KaehlerDifferential K A)) : deRhamModule K A 3 →ₗ[A] A :=
  (deRhamAlgToBase (K := K) A).toLinearMap ∘ₗ
    interiorContraction (b.coord 2) ∘ₗ
    interiorContraction (b.coord 1) ∘ₗ
    interiorContraction (b.coord 0) ∘ₗ
    Submodule.subtype _

/-- Determinant formula for `topCoord3` on any triple wedge `ω₀ ∧ ω₁ ∧ ω₂`! -/
lemma topCoord3_triple {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 3) A (KaehlerDifferential K A))
    (ω₀ ω₁ ω₂ : KaehlerDifferential K A)
    (hmem : ExteriorAlgebra.ι A ω₀ * ExteriorAlgebra.ι A ω₁ * ExteriorAlgebra.ι A ω₂ ∈
      ⋀[A]^3 (KaehlerDifferential K A)) :
    topCoord3 b ⟨ExteriorAlgebra.ι A ω₀ * ExteriorAlgebra.ι A ω₁ * ExteriorAlgebra.ι A ω₂, hmem⟩ =
      Matrix.det (Matrix.of fun i j : Fin 3 => b.coord j (![ω₀, ω₁, ω₂] i)) := by
  change deRhamAlgToBase (K := K) A
    (interiorContraction (b.coord 2)
      (interiorContraction (b.coord 1)
        (interiorContraction (b.coord 0)
          (ExteriorAlgebra.ι A ω₀ * ExteriorAlgebra.ι A ω₁ * ExteriorAlgebra.ι A ω₂)))) = _
  simp only [interiorContraction_mul, interiorContraction_ι, interiorContraction_algebraMap,
    deRhamParity_ι, AlgHom.commutes, map_add, map_neg, map_mul,
    Algebra.algebraMap_self, RingHom.id_apply, mul_zero, zero_mul, add_zero, zero_add,
    neg_zero, neg_neg, neg_mul, mul_neg]
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

lemma topCoord3_vol3 {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A]
    (b : Module.Basis (Fin 3) A (KaehlerDifferential K A)) :
    topCoord3 b (vol3 b) = 1 := by
  rw [vol3, topCoord3_triple, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp

/-- Free `Fin 3`-basis of `Ω¹_{A/K}` on ANY principal localization `f : K[t₀,t₁,t₂] →ₐ[K] A`! -/
def kaehlerBasisOfLoc3 {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (f : MvPolynomial (Fin 3) K →ₐ[K] A) (g : MvPolynomial (Fin 3) K)
    (hloc : letI := f.toRingHom.toAlgebra; IsLocalization.Away g A) :
    Module.Basis (Fin 3) A (KaehlerDifferential K A) := by
  let R := MvPolynomial (Fin 3) K
  let _ : Algebra R A := f.toRingHom.toAlgebra
  have _ : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  have _ : IsLocalization.Away g A := hloc
  have _ : Algebra.FormallyEtale R A :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := A) (Submonoid.powers g)
  exact ((poly3KaehlerBasis K).baseChange A).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R A)

lemma kaehlerBasisOfLoc3_apply {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (f : MvPolynomial (Fin 3) K →ₐ[K] A) (g : MvPolynomial (Fin 3) K)
    (hloc : letI := f.toRingHom.toAlgebra; IsLocalization.Away g A) (k : Fin 3) :
    kaehlerBasisOfLoc3 f g hloc k = KaehlerDifferential.D K A (f (MvPolynomial.X k)) := by
  let R := MvPolynomial (Fin 3) K
  let _ : Algebra R A := f.toRingHom.toAlgebra
  have _ : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  have _ : IsLocalization.Away g A := hloc
  have _ : Algebra.FormallyEtale R A :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := A) (Submonoid.powers g)
  change (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R A)
    (((poly3KaehlerBasis K).baseChange A) k) = _
  rw [Module.Basis.baseChange_apply, poly3KaehlerBasis_apply,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  rfl

/-- Laurent polynomial ring in 3 variables `K[t₀^{±1}, t₁^{±1}, t₂^{±1}]`. -/
abbrev Laurent3 (K : Type u) [Semiring K] := AddMonoidAlgebra K (Fin 3 → ℤ)

lemma laurent3_as_sum {K : Type u} [Semiring K] (f : Laurent3 K) :
    f = ∑ e ∈ f.coeff.support, AddMonoidAlgebra.single e (f.coeff e) := by
  ext e
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases h : e ∈ f.coeff.support
  · rw [Finset.sum_eq_single e]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro e' _ hne; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]
    · intro hnot; exact absurd h hnot
  · rw [Finsupp.notMem_support_iff.mp h]
    exact (Finset.sum_eq_zero fun e' he' => by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by rintro rfl; exact h he')]).symm

/-- Coordinate generators `t_k` and `t_k⁻¹` in `Laurent3 K`. -/
def laurent3T (K : Type u) [CommRing K] (k : Fin 3) : Laurent3 K :=
  AddMonoidAlgebra.single (Pi.single k 1) 1

def laurent3TInv (K : Type u) [CommRing K] (k : Fin 3) : Laurent3 K :=
  AddMonoidAlgebra.single (-Pi.single k 1) 1

lemma laurent3T_mul_inv (K : Type u) [CommRing K] (k : Fin 3) :
    laurent3T K k * laurent3TInv K k = 1 := by
  rw [laurent3T, laurent3TInv, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
  exact AddMonoidAlgebra.one_def.symm

lemma laurent3T_isUnit (K : Type u) [CommRing K] (k : Fin 3) :
    IsUnit (laurent3T K k) :=
  isUnit_iff_exists_inv.mpr ⟨laurent3TInv K k, laurent3T_mul_inv K k⟩

/-- Canonical `K`-algebra inclusion `K[t₀, t₁, t₂] →ₐ[K] Laurent3 K`. -/
def polyToLaurent3 (K : Type u) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] Laurent3 K :=
  MvPolynomial.aeval (laurent3T K)

lemma polyToLaurent3_X (K : Type u) [CommRing K] (k : Fin 3) :
    polyToLaurent3 K (MvPolynomial.X k) = laurent3T K k :=
  MvPolynomial.aeval_X _ k

lemma polyToLaurent3_monomial (K : Type u) [CommRing K] (m : Fin 3 →₀ ℕ) (c : K) :
    polyToLaurent3 K (MvPolynomial.monomial m c) =
      AddMonoidAlgebra.single (fun k : Fin 3 => (m k : ℤ)) c := by
  rw [polyToLaurent3, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hpow : ∀ (k : Fin 3) (n : ℕ),
      (laurent3T K k) ^ n = AddMonoidAlgebra.single (Pi.single k (n : ℤ)) 1 := fun k n => by
    induction n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, Pi.single_zero]
      exact AddMonoidAlgebra.one_def
    | succ n ih =>
      rw [pow_succ, ih, laurent3T, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1; funext j; by_cases hj : j = k
      · subst hj; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hj]
  have hprod : ∏ k : Fin 3, (laurent3T K k) ^ m k =
      AddMonoidAlgebra.single (fun k : Fin 3 => (m k : ℤ)) 1 := by
    rw [Fin.prod_univ_three, hpow, hpow, hpow,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one, mul_one]
    congr 1; funext j; fin_cases j <;> simp
  rw [hprod]
  change AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single (fun k : Fin 3 => (m k : ℤ)) 1 = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

lemma polyToLaurent3_injective (K : Type u) [CommRing K] :
    Function.Injective (polyToLaurent3 K) := by
  intro p q hpq
  ext m
  have h := congrArg (fun f : Laurent3 K => f.coeff (fun k : Fin 3 => (m k : ℤ))) hpq
  have heval : ∀ r : MvPolynomial (Fin 3) K,
      (polyToLaurent3 K r).coeff (fun k : Fin 3 => (m k : ℤ)) = r.coeff m := fun r => by
    conv_lhs => rw [r.as_sum]
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    rw [Finset.sum_eq_single m]
    · rw [polyToLaurent3_monomial, AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_same
    · intro m' _ hne
      rw [polyToLaurent3_monomial, AddMonoidAlgebra.coeff_single]
      refine Finsupp.single_eq_of_ne (fun heq => hne ?_)
      ext k; exact Int.ofNat.inj (congrFun heq k).symm
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, map_zero]; rfl
  rw [heval p, heval q] at h
  exact h

/-- `Laurent3 K` is `IsLocalization.Away (X 0 * X 1 * X 2)` over `K[t₀, t₁, t₂]`! -/
lemma isLocalization_laurent3 (K : Type u) [CommRing K] :
    letI := (polyToLaurent3 K).toRingHom.toAlgebra
    IsLocalization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) K)
      (Laurent3 K) := by
  let _ : Algebra (MvPolynomial (Fin 3) K) (Laurent3 K) := (polyToLaurent3 K).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (polyToLaurent3 K ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ n))
    rw [map_pow, map_mul, map_mul, polyToLaurent3_X, polyToLaurent3_X, polyToLaurent3_X]
    exact ((laurent3T_isUnit K 0).mul (laurent3T_isUnit K 1)).mul (laurent3T_isUnit K 2) |>.pow n
  · intro f
    let M : ℕ := f.coeff.support.sup fun e => (e 0).natAbs + (e 1).natAbs + (e 2).natAbs
    have hM : ∀ e ∈ f.coeff.support, ∀ k : Fin 3, 0 ≤ e k + (M : ℤ) := fun e he k => by
      have hle : (e 0).natAbs + (e 1).natAbs + (e 2).natAbs ≤ M :=
        Finset.le_sup (f := fun e : Fin 3 → ℤ => (e 0).natAbs + (e 1).natAbs + (e 2).natAbs) he
      have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
      have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
      have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
      have hk : (e k).natAbs ≤ M := by fin_cases k <;> dsimp only <;> simp only [h0, h1, h2] <;> omega
      omega
    let g : MvPolynomial (Fin 3) K :=
      ∑ e ∈ f.coeff.support, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun k : Fin 3 => (e k + (M : ℤ)).toNat) (f.coeff e)
    refine ⟨⟨g, ⟨(MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ M, ⟨M, rfl⟩⟩⟩, ?_⟩
    change f * polyToLaurent3 K ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ M) =
      polyToLaurent3 K g
    have hpowM : polyToLaurent3 K ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ M) =
        AddMonoidAlgebra.single (fun _ : Fin 3 => (M : ℤ)) 1 := by
      have hm : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ M =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => M) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_three, map_one, one_mul]
        change (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ M =
          MvPolynomial.X 0 ^ M * MvPolynomial.X 1 ^ M * MvPolynomial.X 2 ^ M
        ring
      rw [hm, polyToLaurent3_monomial]; rfl
    rw [hpowM]
    conv_lhs => rw [laurent3_as_sum f]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [polyToLaurent3_monomial, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext k
    change e k + (M : ℤ) = ((e k + (M : ℤ)).toNat : ℤ)
    exact (Int.toNat_of_nonneg (hM e he k)).symm
  · intro a b hab
    exact ⟨1, by simp [polyToLaurent3_injective K hab]⟩

/-- Free `Fin 3`-basis `{dt₀, dt₁, dt₂}` of `Ω¹_{Laurent3 K / K}`! -/
def laurent3Basis (K : Type u) [Field K] :
    Module.Basis (Fin 3) (Laurent3 K) (KaehlerDifferential K (Laurent3 K)) :=
  kaehlerBasisOfLoc3 (polyToLaurent3 K) (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2)
    (isLocalization_laurent3 K)

lemma laurent3Basis_apply (K : Type u) [Field K] (k : Fin 3) :
    laurent3Basis K k = KaehlerDifferential.D K (Laurent3 K) (laurent3T K k) :=
  (kaehlerBasisOfLoc3_apply (polyToLaurent3 K) _ (isLocalization_laurent3 K) k).trans
    (by rw [polyToLaurent3_X])

/-- **Laurent 3-Torus Residue `laurent3Residue : Ω³(Laurent3 K) →ₗ[K] K`**, extracting the
`t₀⁻¹ t₁⁻¹ t₂⁻¹` coefficient of `topCoord3 (laurent3Basis K) ω`! -/
def laurent3Residue (K : Type u) [Field K] : deRhamModule K (Laurent3 K) 3 →ₗ[K] K where
  toFun ω := (topCoord3 (laurent3Basis K) ω).coeff (fun _ => -1)
  map_add' ω₁ ω₂ := by simp [map_add]
  map_smul' c ω := by
    change (topCoord3 (laurent3Basis K) (c • ω)).coeff (fun _ => -1) =
      c * (topCoord3 (laurent3Basis K) ω).coeff (fun _ => -1)
    rw [show c • ω = algebraMap K (Laurent3 K) c • ω from (algebraMap_smul (Laurent3 K) c ω).symm,
        map_smul]
    change (algebraMap K (Laurent3 K) c * topCoord3 (laurent3Basis K) ω).coeff (fun _ => -1) = _
    rw [← Algebra.smul_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

lemma laurent3Residue_apply (K : Type u) [Field K] (ω : deRhamModule K (Laurent3 K) 3) :
    laurent3Residue K ω = (topCoord3 (laurent3Basis K) ω).coeff (fun _ => -1) := rfl

lemma laurent3Residue_smul_vol3 (K : Type u) [Field K] (f : Laurent3 K) :
    laurent3Residue K (f • vol3 (laurent3Basis K)) = f.coeff (fun _ => -1) := by
  rw [laurent3Residue_apply, map_smul, topCoord3_vol3, smul_eq_mul, mul_one]

end Laurent3Residue

/-- Bundled rank-3 top-form / 4-form vanishing and Laurent 3-torus exactness theorems. -/
structure Laurent3TheoremsProp : Prop where
  deRhamModule_three_eq_smul_vol3 :
    ∀ {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A]
      (b : Module.Basis (Fin 3) A (KaehlerDifferential K A)) (ω : deRhamModule K A 3),
      ω = topCoord3 b ω • vol3 b
  deRhamModule_four_subsingleton_of_basis3 :
    ∀ {K : Type u} [CommRing K] {A : Type u} [CommRing A] [Algebra K A]
      (_b : Module.Basis (Fin 3) A (KaehlerDifferential K A)),
      Subsingleton (deRhamModule K A 4)
  laurent3Residue_diff_eq_zero :
    ∀ (K : Type u) [Field K] (η : deRhamModule K (Laurent3 K) 2),
      laurent3Residue K (deRhamDiff K (Laurent3 K) 2 η) = 0

end FptResidueLaw


