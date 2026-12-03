-- Prove2me | Definitions.hex_1c.hex_f3.Def_HodgeComputerFPT_PurityThreefold_Kaehler
-- name    : HodgeComputerFPT_PurityThreefold_Kaehler
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:45:28.360125+00:00
-- url     : https://prove2.me/theorems/1cf31de6-8f7b-5435-9e0f-378efaf00972
-- title:
--   HodgeComputer definitions: PurityThreefold Kaehler
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityThreefold_Kaehler` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityThreefold.lean

import Definitions.hex_56.hex_e2.Def_HodgeComputerFPT_PurityAffine3API
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section KaehlerDerivations

/-- Master `Ω¹`-basis builder on any formally étale extension (e.g., any localization) `C → S`:
if `D : Fin n → Derivation K C S` are dual to `x : Fin n → C` and expand `D K S (alg r)` for every
`r : C`, then `![D K S (alg (x 0)), …, D K S (alg (x (n-1)))]` is a free `S`-basis of `Ω[S⁄K]`. -/
def kaehlerBasisOfDerivations {K C S : Type u} [CommRing K] [CommRing C] [CommRing S]
    [Algebra K C] [Algebra K S] [Algebra C S] [IsScalarTower K C S] [Algebra.FormallyEtale C S]
    {n : ℕ} (x : Fin n → C) (D : Fin n → Derivation K C S)
    (hspan : ∀ r : C, KaehlerDifferential.D K S (algebraMap C S r) =
      ∑ j : Fin n, D j r • KaehlerDifferential.D K S (algebraMap C S (x j)))
    (hdual : ∀ i j : Fin n, D i (x j) = if i = j then 1 else 0) :
    Module.Basis (Fin n) S (KaehlerDifferential K S) := by
  let e : S ⊗[C] KaehlerDifferential K C ≃ₗ[S] KaehlerDifferential K S :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K C S
  let L : Fin n → (KaehlerDifferential K S →ₗ[S] S) := fun i =>
    (LinearMap.liftBaseChange S (D i).liftKaehlerDifferential).comp e.symm.toLinearMap
  have hL : ∀ (i : Fin n) (r : C),
      L i (KaehlerDifferential.D K S (algebraMap C S r)) = D i r := fun i r => by
    dsimp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  let toFun : (Fin n → S) →ₗ[S] KaehlerDifferential K S :=
    { toFun := fun c => ∑ j : Fin n, c j • KaehlerDifferential.D K S (algebraMap C S (x j))
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let invFun : KaehlerDifferential K S →ₗ[S] (Fin n → S) :=
    { toFun := fun ω i => L i ω
      map_add' := fun ω₁ ω₂ => by ext i; exact map_add (L i) ω₁ ω₂
      map_smul' := fun s ω => by ext i; exact map_smul (L i) s ω }
  have hleft : invFun.comp toFun = LinearMap.id := by
    apply LinearMap.ext; intro c; ext i
    change L i (∑ j : Fin n, c j • KaehlerDifferential.D K S (algebraMap C S (x j))) = c i
    rw [map_sum]
    have hterm : ∀ j : Fin n,
        L i (c j • KaehlerDifferential.D K S (algebraMap C S (x j))) =
          if i = j then c j else 0 := fun j => by
      rw [map_smul, hL i (x j), hdual i j]
      split_ifs <;> simp
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hright : toFun.comp invFun = LinearMap.id := by
    apply LinearMap.ext; intro ω
    have hω : ω = e (e.symm ω) := (e.apply_symm_apply ω).symm
    rw [hω]
    generalize e.symm ω = z
    refine TensorProduct.induction_on z (by simp) ?_ ?_
    · intro s η
      have hst : s ⊗ₜ[C] η = s • ((1 : S) ⊗ₜ[C] η) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hst, map_smul, map_smul, LinearMap.id_apply]
      congr 1
      have hη : η ∈ Submodule.span C (Set.range (KaehlerDifferential.D K C)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hη
      · rintro _ ⟨r, rfl⟩
        have he1 : e ((1 : S) ⊗ₜ[C] KaehlerDifferential.D K C r) =
            KaehlerDifferential.D K S (algebraMap C S r) := by
          rw [← KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K C S r]
          exact e.apply_symm_apply _
        rw [he1]
        change ∑ j : Fin n, L j (KaehlerDifferential.D K S (algebraMap C S r)) •
            KaehlerDifferential.D K S (algebraMap C S (x j)) =
          KaehlerDifferential.D K S (algebraMap C S r)
        simp_rw [hL]
        exact (hspan r).symm
      · simp
      · intro η₁ η₂ _ _ h₁ h₂
        rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
      · intro c η₁ _ h₁
        have hsmul : (1 : S) ⊗ₜ[C] (c • η₁) = algebraMap C S c • ((1 : S) ⊗ₜ[C] η₁) := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul,
            mul_one]
        rw [hsmul, map_smul, map_smul, h₁]
    · intro z₁ z₂ h₁ h₂
      simp only [LinearMap.id_apply] at h₁ h₂ ⊢
      rw [map_add, map_add, h₁, h₂]
  exact Module.Basis.ofEquivFun (LinearEquiv.ofLinearMap invFun toFun hleft hright)

lemma kaehlerBasisOfDerivations_apply {K C S : Type u} [CommRing K] [CommRing C] [CommRing S]
    [Algebra K C] [Algebra K S] [Algebra C S] [IsScalarTower K C S] [Algebra.FormallyEtale C S]
    {n : ℕ} (x : Fin n → C) (D : Fin n → Derivation K C S)
    (hspan : ∀ r : C, KaehlerDifferential.D K S (algebraMap C S r) =
      ∑ j : Fin n, D j r • KaehlerDifferential.D K S (algebraMap C S (x j)))
    (hdual : ∀ i j : Fin n, D i (x j) = if i = j then 1 else 0) (i : Fin n) :
    kaehlerBasisOfDerivations x D hspan hdual i =
      KaehlerDifferential.D K S (algebraMap C S (x i)) := by
  classical
  unfold kaehlerBasisOfDerivations
  rw [Module.Basis.coe_ofEquivFun]
  change ∑ j : Fin n, (Pi.single (M := fun _ : Fin n => S) i (1 : S) j) •
      KaehlerDifferential.D K S (algebraMap C S (x j)) =
    KaehlerDifferential.D K S (algebraMap C S (x i))
  simp [Pi.single_apply]

/-- Bundled partial derivations `∂_0, ∂_1, ∂_2 : Derivation K (Poly3 K) (Poly3 K)` transported from
`MvPolynomial.pderiv` via `mvPoly3Equiv K`. -/
def poly3PDeriv (K : Type u) [CommRing K] (j : Fin 3) : Derivation K (Poly3 K) (Poly3 K) where
  toFun p := mvPoly3Equiv K (MvPolynomial.pderiv j ((mvPoly3Equiv K).symm p))
  map_add' p q := by simp
  map_smul' c p := by simp
  map_one_eq_zero' := by simp
  leibniz' p q := by
    change mvPoly3Equiv K (MvPolynomial.pderiv j ((mvPoly3Equiv K).symm (p * q))) =
      p • mvPoly3Equiv K (MvPolynomial.pderiv j ((mvPoly3Equiv K).symm q)) +
      q • mvPoly3Equiv K (MvPolynomial.pderiv j ((mvPoly3Equiv K).symm p))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      (mvPoly3Equiv K).apply_symm_apply, (mvPoly3Equiv K).apply_symm_apply]
    rfl

lemma poly3PDeriv_smul {K : Type u} [CommRing K] (j : Fin 3) (c : K) (p : Poly3 K) :
    poly3PDeriv K j (c • p) = c • poly3PDeriv K j p := by
  change mvPoly3Equiv K (MvPolynomial.pderiv j ((mvPoly3Equiv K).symm (c • p))) = _
  simp; rfl

lemma poly3PDeriv_Y {K : Type u} [CommRing K] (i j : Fin 3) :
    poly3PDeriv K i (![poly3Y0 K, poly3Y1 K, poly3Y2 K] j) = if i = j then 1 else 0 := by
  have hY : (mvPoly3Equiv K).symm (![poly3Y0 K, poly3Y1 K, poly3Y2 K] j) = MvPolynomial.X j := by
    fin_cases j
    · exact (mvPoly3Equiv K).symm_apply_eq.mpr mvPoly3Equiv_X0.symm
    · exact (mvPoly3Equiv K).symm_apply_eq.mpr mvPoly3Equiv_X1.symm
    · exact (mvPoly3Equiv K).symm_apply_eq.mpr mvPoly3Equiv_X2.symm
  change mvPoly3Equiv K (MvPolynomial.pderiv i ((mvPoly3Equiv K).symm _)) = _
  rw [hY, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

private lemma coeff_poly2Deriv0 {K : Type u} [CommRing K] (p : Poly2 K) (n : ℕ) :
    (poly2Deriv0 p).coeff n = (p.coeff n).derivative := by
  classical
  unfold poly2Deriv0
  have hsum : (∑ i ∈ p.support, Polynomial.monomial i (p.coeff i).derivative).coeff n =
      ∑ i ∈ p.support, (Polynomial.monomial i (p.coeff i).derivative).coeff n :=
    Polynomial.finsetSum_coeff _ _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' p.support n]
  by_cases hn : n ∈ p.support
  · simp [hn]
  · simp [hn, Polynomial.notMem_support_iff.mp hn]

private lemma coeff_poly3Deriv0 {K : Type u} [CommRing K] (p : Poly3 K) (n : ℕ) :
    (poly3Deriv0 p).coeff n = poly2Deriv0 (p.coeff n) := by
  classical
  unfold poly3Deriv0
  have hsum : (∑ i ∈ p.support, Polynomial.monomial i (poly2Deriv0 (p.coeff i))).coeff n =
      ∑ i ∈ p.support, (Polynomial.monomial i (poly2Deriv0 (p.coeff i))).coeff n :=
    Polynomial.finsetSum_coeff _ _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' p.support n]
  by_cases hn : n ∈ p.support
  · simp [hn]
  · simp [hn, Polynomial.notMem_support_iff.mp hn, poly2Deriv0]

private lemma coeff_poly3Deriv1 {K : Type u} [CommRing K] (p : Poly3 K) (n : ℕ) :
    (poly3Deriv1 p).coeff n = (p.coeff n).derivative := by
  classical
  unfold poly3Deriv1
  have hsum : (∑ i ∈ p.support, Polynomial.monomial i (p.coeff i).derivative).coeff n =
      ∑ i ∈ p.support, (Polynomial.monomial i (p.coeff i).derivative).coeff n :=
    Polynomial.finsetSum_coeff _ _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' p.support n]
  by_cases hn : n ∈ p.support
  · simp [hn]
  · simp [hn, Polynomial.notMem_support_iff.mp hn]

lemma poly3PDeriv_zero_eq {K : Type u} [CommRing K] (p : Poly3 K) :
    poly3PDeriv K 0 p = poly3Deriv0 p := by
  obtain ⟨q, rfl⟩ := (mvPoly3Equiv K).surjective p
  change mvPoly3Equiv K (MvPolynomial.pderiv 0 ((mvPoly3Equiv K).symm (mvPoly3Equiv K q))) = _
  rw [(mvPoly3Equiv K).symm_apply_apply]
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.pderiv_C, map_zero]
    have hC : mvPoly3Equiv K (MvPolynomial.C c) = Polynomial.C (Polynomial.C (Polynomial.C c)) :=
      (mvPoly3Equiv K).commutes c
    rw [hC]
    refine (poly_ext fun n => ?_).symm
    rw [coeff_poly3Deriv0, Polynomial.coeff_zero]
    refine poly_ext fun k => ?_
    rw [coeff_poly2Deriv0, Polynomial.coeff_zero, Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_C]; split_ifs <;> simp
    · simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, poly3Deriv0_add, hf, hg]
  | mul_X f j hf =>
    have hmul : ∀ a b : Poly3 K, poly3Deriv0 (a * b) = a * poly3Deriv0 b + b * poly3Deriv0 a := by
      intro a b
      have h2 : ∀ u v : Poly2 K, poly2Deriv0 (u * v) = u * poly2Deriv0 v + v * poly2Deriv0 u := by
        intro u v
        refine poly_ext fun n => ?_
        rw [coeff_poly2Deriv0, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
          Polynomial.coeff_mul, map_sum]
        simp_rw [Polynomial.derivative_mul, coeff_poly2Deriv0]
        rw [Finset.sum_add_distrib, add_comm]
        refine congrArg₂ (· + ·) rfl ?_
        exact (Finset.sum_congr rfl fun xy _ => mul_comm _ _).trans
          (Finset.Nat.sum_antidiagonal_swap (n := n)
            (f := fun xy => v.coeff xy.1 * (u.coeff xy.2).derivative))
      refine poly_ext fun n => ?_
      rw [coeff_poly3Deriv0, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
        Polynomial.coeff_mul]
      have hsum : poly2Deriv0 (∑ xy ∈ Finset.antidiagonal n, a.coeff xy.1 * b.coeff xy.2) =
          ∑ xy ∈ Finset.antidiagonal n, poly2Deriv0 (a.coeff xy.1 * b.coeff xy.2) := by
        induction Finset.antidiagonal n using Finset.induction_on with
        | empty => simp [poly2Deriv0]
        | insert x s hx ihs => rw [Finset.sum_insert hx, Finset.sum_insert hx, poly2Deriv0_add, ihs]
      rw [hsum]
      simp_rw [h2, coeff_poly3Deriv0]
      rw [Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) rfl ?_
      exact Finset.Nat.sum_antidiagonal_swap (n := n)
        (f := fun xy => b.coeff xy.1 * poly2Deriv0 (a.coeff xy.2))
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf, map_mul, hmul]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · rw [MvPolynomial.pderiv_X_self, map_one, mul_one, mvPoly3Equiv_X0]
      have hX0 : poly3Deriv0 (poly3Y0 K) = 1 := by
        refine poly_ext fun n => ?_
        rw [coeff_poly3Deriv0, poly3Y0, Polynomial.coeff_C, Polynomial.coeff_one]
        split_ifs
        · refine poly_ext fun k => ?_
          rw [coeff_poly2Deriv0, Polynomial.coeff_C, Polynomial.coeff_one]
          split_ifs <;> simp
        · simp [poly2Deriv0]
      rw [hX0, mul_one]; ring
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), map_zero, mul_zero, add_zero,
        mvPoly3Equiv_X1]
      have hX1 : poly3Deriv0 (poly3Y1 K) = 0 := by
        refine poly_ext fun n => ?_
        rw [coeff_poly3Deriv0, poly3Y1, Polynomial.coeff_C, Polynomial.coeff_zero]
        split_ifs
        · refine poly_ext fun k => ?_
          rw [coeff_poly2Deriv0, Polynomial.coeff_X, Polynomial.coeff_zero]
          split_ifs <;> simp
        · simp [poly2Deriv0]
      rw [hX1, mul_zero, zero_add]; ring
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0), map_zero, mul_zero, add_zero,
        mvPoly3Equiv_X2]
      have hX2 : poly3Deriv0 (poly3Y2 K) = 0 := by
        refine poly_ext fun n => ?_
        rw [coeff_poly3Deriv0, poly3Y2, Polynomial.coeff_X, Polynomial.coeff_zero]
        split_ifs
        · refine poly_ext fun k => ?_
          rw [coeff_poly2Deriv0, Polynomial.coeff_one, Polynomial.coeff_zero]
          split_ifs <;> simp
        · simp [poly2Deriv0]
      rw [hX2, mul_zero, zero_add]; ring

lemma poly3PDeriv_one_eq {K : Type u} [CommRing K] (p : Poly3 K) :
    poly3PDeriv K 1 p = poly3Deriv1 p := by
  obtain ⟨q, rfl⟩ := (mvPoly3Equiv K).surjective p
  change mvPoly3Equiv K (MvPolynomial.pderiv 1 ((mvPoly3Equiv K).symm (mvPoly3Equiv K q))) = _
  rw [(mvPoly3Equiv K).symm_apply_apply]
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.pderiv_C, map_zero]
    have hC : mvPoly3Equiv K (MvPolynomial.C c) = Polynomial.C (Polynomial.C (Polynomial.C c)) :=
      (mvPoly3Equiv K).commutes c
    rw [hC]
    refine (poly_ext fun n => ?_).symm
    rw [coeff_poly3Deriv1, Polynomial.coeff_C, Polynomial.coeff_zero]
    split_ifs <;> simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, poly3Deriv1_add, hf, hg]
  | mul_X f j hf =>
    have hmul : ∀ a b : Poly3 K, poly3Deriv1 (a * b) = a * poly3Deriv1 b + b * poly3Deriv1 a := by
      intro a b
      refine poly_ext fun n => ?_
      rw [coeff_poly3Deriv1, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
        Polynomial.coeff_mul, map_sum]
      simp_rw [Polynomial.derivative_mul, coeff_poly3Deriv1]
      rw [Finset.sum_add_distrib, add_comm]
      refine congrArg₂ (· + ·) rfl ?_
      exact (Finset.sum_congr rfl fun xy _ => mul_comm _ _).trans
        (Finset.Nat.sum_antidiagonal_swap (n := n)
          (f := fun xy => b.coeff xy.1 * (a.coeff xy.2).derivative))
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf, map_mul, hmul]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), map_zero, mul_zero, add_zero,
        mvPoly3Equiv_X0]
      have hX0 : poly3Deriv1 (poly3Y0 K) = 0 := by
        refine poly_ext fun n => ?_
        rw [coeff_poly3Deriv1, poly3Y0, Polynomial.coeff_C, Polynomial.coeff_zero]
        split_ifs <;> simp
      rw [hX0, mul_zero, zero_add]; ring
    · rw [MvPolynomial.pderiv_X_self, map_one, mul_one, mvPoly3Equiv_X1]
      have hX1 : poly3Deriv1 (poly3Y1 K) = 1 := by
        refine poly_ext fun n => ?_
        rw [coeff_poly3Deriv1, poly3Y1, Polynomial.coeff_C, Polynomial.coeff_one]
        split_ifs <;> simp
      rw [hX1, mul_one]; ring
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), map_zero, mul_zero, add_zero,
        mvPoly3Equiv_X2]
      have hX2 : poly3Deriv1 (poly3Y2 K) = 0 := by
        refine poly_ext fun n => ?_
        rw [coeff_poly3Deriv1, poly3Y2, Polynomial.coeff_X, Polynomial.coeff_zero]
        split_ifs <;> simp
      rw [hX2, mul_zero, zero_add]; ring

lemma poly3PDeriv_two_eq {K : Type u} [CommRing K] (p : Poly3 K) :
    poly3PDeriv K 2 p = p.derivative := by
  obtain ⟨q, rfl⟩ := (mvPoly3Equiv K).surjective p
  change mvPoly3Equiv K (MvPolynomial.pderiv 2 ((mvPoly3Equiv K).symm (mvPoly3Equiv K q))) = _
  rw [(mvPoly3Equiv K).symm_apply_apply]
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.pderiv_C, map_zero]
    have hC : mvPoly3Equiv K (MvPolynomial.C c) = Polynomial.C (Polynomial.C (Polynomial.C c)) :=
      (mvPoly3Equiv K).commutes c
    rw [hC]; simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, Polynomial.derivative_add, hf, hg]
  | mul_X f j hf =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf, map_mul, Polynomial.derivative_mul]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), map_zero, mul_zero, add_zero,
        mvPoly3Equiv_X0]
      have hX0 : (poly3Y0 K).derivative = 0 := by simp [poly3Y0]
      rw [hX0, mul_zero, add_zero]
    · rw [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), map_zero, mul_zero, add_zero,
        mvPoly3Equiv_X1]
      have hX1 : (poly3Y1 K).derivative = 0 := by simp [poly3Y1]
      rw [hX1, mul_zero, add_zero]
    · rw [MvPolynomial.pderiv_X_self, map_one, mul_one, mvPoly3Equiv_X2]
      have hX2 : (poly3Y2 K).derivative = 1 := by simp [poly3Y2]
      rw [hX2, mul_one, add_comm]

lemma kaehlerD_poly3_pderiv {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (φ : Poly3 K →ₐ[K] R) (q : Poly3 K) :
    KaehlerDifferential.D K R (φ q) =
      φ (poly3PDeriv K 0 q) • KaehlerDifferential.D K R (φ (poly3Y0 K)) +
      φ (poly3PDeriv K 1 q) • KaehlerDifferential.D K R (φ (poly3Y1 K)) +
      φ (poly3PDeriv K 2 q) • KaehlerDifferential.D K R (φ (poly3Y2 K)) := by
  rw [poly3PDeriv_zero_eq, poly3PDeriv_one_eq, poly3PDeriv_two_eq]
  exact kaehlerD_poly3 φ q

end KaehlerDerivations

end FptCech


