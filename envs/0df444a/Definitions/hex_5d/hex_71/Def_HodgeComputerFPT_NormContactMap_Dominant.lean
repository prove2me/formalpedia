-- Prove2me | Definitions.hex_5d.hex_71.Def_HodgeComputerFPT_NormContactMap_Dominant
-- name    : HodgeComputerFPT_NormContactMap_Dominant
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:03:50.455429+00:00
-- url     : https://prove2.me/theorems/5d713d93-307d-548a-b449-cd927d1154a3
-- title:
--   HodgeComputer definitions: NormContactMap Dominant
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_NormContactMap_Dominant` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactMap.lean

import Definitions.hex_c6.hex_89.Def_HodgeComputerFPT_NormContactMap_Dominant1
import Theorems.hex_1f.hex_c8.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactMap_alg_toolkit
import Theorems.hex_bb.hex_da.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactMap_dominant1

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

theorem mvPolynomial_chain_rule {R : Type} [CommRing R] {m n : ℕ}
    (g : Fin m → MvPolynomial (Fin n) R) (P : MvPolynomial (Fin m) R) (j : Fin n) :
    MvPolynomial.pderiv j (MvPolynomial.aeval g P) =
      ∑ i : Fin m, MvPolynomial.aeval g (MvPolynomial.pderiv i P) * MvPolynomial.pderiv j (g i) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_alg_toolkit.mvPolynomial_chain_rule g P j

theorem mvPolynomial_aeval_injective_of_jac_det_ne_zero {F : Type} [Field F] [CharZero F]
    {m n : ℕ} (g : Fin m → MvPolynomial (Fin n) F)
    (piv : Fin m → Fin n) (x₀ : Fin n → F)
    (hdet : (Matrix.of fun i j : Fin m =>
      MvPolynomial.eval x₀ (MvPolynomial.pderiv (piv j) (g i))).det ≠ 0) :
    Function.Injective (MvPolynomial.aeval (R := F) g) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_alg_toolkit.mvPolynomial_aeval_injective_of_jac_det_ne_zero g piv x₀ hdet

theorem exists_nonzero_poly_relation_of_injective_mvPoly_end {F : Type} [Field F] {n : ℕ}
    (φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F) (hφ : Function.Injective φ)
    (f : MvPolynomial (Fin n) F) :
    ∃ (N : ℕ) (P : Fin (N + 1) → MvPolynomial (Fin n) F),
      (∃ k, P k ≠ 0) ∧ (∑ k : Fin (N + 1), φ (P k) * f ^ k.val) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_alg_toolkit.exists_nonzero_poly_relation_of_injective_mvPoly_end φ hφ f

theorem sylvester_degD_surj_of_seed {n r D : ℕ}
    (d : Fin r → ℕ) (hd : ∀ j, d j ≤ D)
    (g : Fin r → MvPolynomial (Fin 4) (MvPolynomial (Fin n) ℂ))
    (hg : ∀ j, (g j).IsHomogeneous (d j))
    (z₀ : Fin n → ℂ)
    (hseed : ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = D →
      ∃ q : Fin r → MvPolynomial (Fin 4) ℂ,
        (∀ j, (q j).IsHomogeneous (D - d j)) ∧
        MvPolynomial.monomial e (1 : ℂ) =
          ∑ j : Fin r, q j * MvPolynomial.map (MvPolynomial.eval z₀) (g j)) :
    ∃ δ : MvPolynomial (Fin n) ℂ,
      MvPolynomial.eval z₀ δ ≠ 0 ∧
      ∀ {B : Type} [CommRing B] (θ : MvPolynomial (Fin n) ℂ →+* B),
        IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = D →
          ∃ q : Fin r → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (D - d j)) ∧
            MvPolynomial.monomial e (1 : B) =
              ∑ j : Fin r, q j * MvPolynomial.map θ (g j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_alg_toolkit.sylvester_degD_surj_of_seed d hd g hg z₀ hseed

theorem psiPoly_eq_sum_E44 {R : Type} [CommRing R] (z : Fin 45 → R) :
    psiPoly z = ∑ e : Fin 44, MvPolynomial.monomial (toExp (E44 e)) (psiCoord e z) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_dominant1.psiPoly_eq_sum_E44 z

theorem map_universalH_psiPullback :
    MvPolynomial.map (psiPullback ℂ).toRingHom (FptMonomials.universalH ℂ) = psiPoly zVars :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_dominant1.map_universalH_psiPullback

theorem pderiv_psiCoordPoly_eq_psiJac (e : Fin 44) (j : Fin 45) :
    MvPolynomial.pderiv j (psiCoordPoly ℂ e) = psiJac zVars e j :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_dominant1.pderiv_psiCoordPoly_eq_psiJac e j

theorem psiPullback_injective : Function.Injective (psiPullback ℂ) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_dominant1.psiPullback_injective

theorem psiPullbackExt_injective : Function.Injective psiPullbackExt :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_dominant1.psiPullbackExt_injective

theorem psiSubmonoid_le_nonZeroDivisors : psiSubmonoid ≤ nonZeroDivisors ZPoly :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_dominant1.psiSubmonoid_le_nonZeroDivisors

abbrev R0 := Localization psiSubmonoid

instance : IsDomain R0 :=
  IsLocalization.isDomain_of_le_nonZeroDivisors R0 psiSubmonoid_le_nonZeroDivisors

/-- Canonical ring map `K →+* R₀` making `R₀` a `K`-algebra. -/
def kToR0 : K →+* R0 :=
  IsLocalization.map (M := nonZeroDivisors FptSymbols.ParamPoly) (T := psiSubmonoid)
    R0 (psiPullback ℂ).toRingHom (by
      intro x hx
      exact ⟨x, hx, rfl⟩)

instance : Algebra K R0 := kToR0.toAlgebra

/-- Canonical embedding `R₀ ↪ L_Γ = Frac(ℂ[z])`. -/
def r0ToLGamma : R0 →+* LGamma :=
  IsLocalization.map (M := psiSubmonoid) (T := nonZeroDivisors ZPoly)
    LGamma (RingHom.id ZPoly) (fun _ hx => psiSubmonoid_le_nonZeroDivisors hx)

theorem r0ToLGamma_algebraMap (p : ZPoly) :
    r0ToLGamma (algebraMap ZPoly R0 p) = algebraMap ZPoly LGamma p := by
  simpa [r0ToLGamma] using
    IsLocalization.map_eq (M := psiSubmonoid) (T := nonZeroDivisors ZPoly)
      (S := R0) (Q := LGamma) (g := RingHom.id ZPoly)
      (fun _ hx => psiSubmonoid_le_nonZeroDivisors hx) p

theorem r0ToLGamma_injective : Function.Injective r0ToLGamma := by
  intro x y hxy
  obtain ⟨⟨a1, s1⟩, rfl⟩ := IsLocalization.mk'_surjective psiSubmonoid x
  obtain ⟨⟨a2, s2⟩, rfl⟩ := IsLocalization.mk'_surjective psiSubmonoid y
  dsimp only at hxy ⊢
  have hmul : r0ToLGamma (algebraMap ZPoly R0 (a1 * s2.1)) =
      r0ToLGamma (algebraMap ZPoly R0 (a2 * s1.1)) := by
    have h1 : algebraMap ZPoly R0 a1 = IsLocalization.mk' R0 a1 s1 * algebraMap ZPoly R0 s1.1 :=
      (IsLocalization.mk'_spec' R0 a1 s1).symm.trans (mul_comm _ _)
    have h2 : algebraMap ZPoly R0 a2 = IsLocalization.mk' R0 a2 s2 * algebraMap ZPoly R0 s2.1 :=
      (IsLocalization.mk'_spec' R0 a2 s2).symm.trans (mul_comm _ _)
    simp only [map_mul, h1, h2, hxy]
    ring
  rw [r0ToLGamma_algebraMap, r0ToLGamma_algebraMap] at hmul
  have heq : a1 * s2.1 = a2 * s1.1 := IsFractionRing.injective ZPoly LGamma hmul
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap ZPoly R0) (by rw [mul_comm, mul_comm s1.1, heq])

/-- Canonical field embedding `K ↪ L_Γ`. -/
def kToLGamma : K →+* LGamma := r0ToLGamma.comp kToR0

theorem kToLGamma_algebraMap (a : FptSymbols.ParamPoly) :
    kToLGamma (algebraMap FptSymbols.ParamPoly K a) = algebraMap ZPoly LGamma (psiPullback ℂ a) := by
  change r0ToLGamma (kToR0 (algebraMap FptSymbols.ParamPoly K a)) = _
  have h1 : kToR0 (algebraMap FptSymbols.ParamPoly K a) = algebraMap ZPoly R0 (psiPullback ℂ a) :=
    IsLocalization.map_eq (M := nonZeroDivisors FptSymbols.ParamPoly) (T := psiSubmonoid)
      (S := K) (Q := R0) (g := (psiPullback ℂ).toRingHom) (fun x hx => ⟨x, hx, rfl⟩) a
  rw [h1, r0ToLGamma_algebraMap]

instance : Algebra K LGamma := kToLGamma.toAlgebra

/-- Free parameter `t = z_43` in `R₀` and `L_Γ`. -/
def tParamR0 : R0 := algebraMap ZPoly R0 (MvPolynomial.X ⟨43, by omega⟩)
def tParamL : LGamma := algebraMap ZPoly LGamma (MvPolynomial.X ⟨43, by omega⟩)

theorem r0ToLGamma_tParamR0 : r0ToLGamma tParamR0 = tParamL :=
  r0ToLGamma_algebraMap (MvPolynomial.X ⟨43, by omega⟩)

/-- `t = z_43` is transcendental over `K`: `aeval tParamL : K[X] →ₐ[K] L_Γ` is injective. -/
theorem tParamL_transcendental :
    Function.Injective (Polynomial.aeval (R := K) tParamL) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hpne
  let q : Polynomial FptSymbols.ParamPoly :=
    IsLocalization.integerNormalization (nonZeroDivisors FptSymbols.ParamPoly) p
  obtain ⟨d, _, hq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors FptSymbols.ParamPoly) p
  have hqne : q ≠ 0 :=
    (IsFractionRing.integerNormalization_eq_zero_iff (A := FptSymbols.ParamPoly) (K := K)).not.mpr hpne
  let toZ : Polynomial FptSymbols.ParamPoly ≃ₐ[ℂ] ZPoly := (MvPolynomial.finSuccEquiv ℂ 44).symm
  have hfinSucc_rename : ∀ a : FptSymbols.ParamPoly,
      MvPolynomial.finSuccEquiv ℂ 44 (MvPolynomial.rename Fin.succ a) = Polynomial.C a := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.rename_C]
      change MvPolynomial.finSuccEquiv ℂ 44 (algebraMap ℂ ZPoly c) = Polynomial.C (algebraMap ℂ FptSymbols.ParamPoly c)
      rw [AlgEquiv.commutes]
      rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv, Polynomial.C_add]
    | mul_X u i ih =>
      rw [map_mul, map_mul, ih, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ, Polynomial.C_mul]
  have hC : ∀ a : FptSymbols.ParamPoly, toZ (Polynomial.C a) = MvPolynomial.rename Fin.succ a := by
    intro a
    apply (MvPolynomial.finSuccEquiv ℂ 44).injective
    rw [AlgEquiv.apply_symm_apply, hfinSucc_rename]
  have hX : toZ Polynomial.X = MvPolynomial.X 0 := by
    apply (MvPolynomial.finSuccEquiv ℂ 44).injective
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero]
  have hren : ∀ a : FptSymbols.ParamPoly, psiPullbackExt (MvPolynomial.rename Fin.succ a) = psiPullback ℂ a := by
    intro a
    simp only [psiPullbackExt, psiPullback, MvPolynomial.aeval_rename]
    rfl
  have hcomp : algebraMap ZPoly LGamma (psiPullbackExt (toZ q)) = 0 := by
    have hmap : algebraMap ZPoly LGamma (psiPullbackExt (toZ q)) =
        Polynomial.aeval (R := K) tParamL (Polynomial.map (algebraMap FptSymbols.ParamPoly K) q) := by
      induction q using Polynomial.induction_on with
      | C a =>
        rw [hC a, Polynomial.map_C, Polynomial.aeval_C, hren a]
        exact (kToLGamma_algebraMap a).symm
      | add p1 p2 hp1 hp2 =>
        simp only [map_add, Polynomial.map_add, hp1, hp2]
      | monomial n a _ =>
        rw [map_mul, map_pow, hC a, hX, map_mul, map_pow,
          map_mul, map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hren a]
        have h0 : psiPullbackExt (MvPolynomial.X 0) = MvPolynomial.X ⟨43, by omega⟩ := by
          simp [psiPullbackExt, psiCoordExt, Fin.cons_zero]
        rw [h0]
        congr 1
        exact (kToLGamma_algebraMap a).symm
    rw [hmap, hq, Algebra.smul_def, map_mul, hp, mul_zero]
  have hzero : psiPullbackExt (toZ q) = 0 :=
    IsFractionRing.injective ZPoly LGamma (hcomp.trans (map_zero _).symm)
  have htoZ0 : toZ q = 0 := psiPullbackExt_injective (hzero.trans (map_zero _).symm)
  exact hqne (toZ.injective (htoZ0.trans (map_zero _).symm))

/-- The rational function subfield `K(t) = Frac(K[t])` embedded in `L_Γ`. -/
abbrev KtField := FractionRing (Polynomial K)

/-- Canonical `K`-algebra embedding `K[t] ↪ L_Γ`. -/
def polyKToLGamma : Polynomial K →ₐ[K] LGamma := Polynomial.aeval tParamL

instance : Algebra (Polynomial K) LGamma := polyKToLGamma.toRingHom.toAlgebra
instance : IsScalarTower K (Polynomial K) LGamma :=
  IsScalarTower.of_algebraMap_eq fun c => (polyKToLGamma.commutes c).symm

/-- Canonical field embedding `K(t) ↪ L_Γ`. -/
def ktToLGamma : KtField →+* LGamma :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial K)) (g := polyKToLGamma.toRingHom)
    (fun ⟨p, hp⟩ => by
      have hpne : p ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hp
      exact isUnit_iff_ne_zero.mpr (fun h0 => hpne (tParamL_transcendental (h0.trans (map_zero _).symm))))

instance : Algebra KtField LGamma := ktToLGamma.toAlgebra
instance : IsScalarTower (Polynomial K) KtField LGamma :=
  IsScalarTower.of_algebraMap_eq fun p =>
    (IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ p).symm
instance : IsScalarTower K KtField LGamma :=
  IsScalarTower.of_algebraMap_eq fun c => by
    have h1 := IsScalarTower.algebraMap_apply K (Polynomial K) KtField c
    have h2 := IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma (algebraMap K (Polynomial K) c)
    rw [← h1] at h2
    exact (IsScalarTower.algebraMap_apply K (Polynomial K) LGamma c).trans h2

/-- Every generator `z_j ∈ L_Γ` is algebraic over `K(t)`. -/
theorem isAlgebraic_zVar_over_Kt (j : Fin 45) :
    IsAlgebraic KtField (algebraMap ZPoly LGamma (MvPolynomial.X j)) := by
  obtain ⟨N, P, ⟨k0, hk0⟩, hrel⟩ :=
    exists_nonzero_poly_relation_of_injective_mvPoly_end psiPullbackExt psiPullbackExt_injective
      (MvPolynomial.X j)
  -- Convert each `P k ∈ ℂ[X_0..X_44]` into `q_k ∈ K[t]` by mapping `X_0 ↦ X` and `X_{i+1} ↦ t_i ∈ K`:
  let toPolyK : ZPoly →ₐ[ℂ] Polynomial K :=
    MvPolynomial.aeval (Fin.cons Polynomial.X
      (fun i : Fin 44 => Polynomial.C (algebraMap FptSymbols.ParamPoly K (MvPolynomial.X i))))
  have htoPolyK_compat : ∀ f : ZPoly,
      algebraMap ZPoly LGamma (psiPullbackExt f) = polyKToLGamma (toPolyK f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      have h1 : psiPullbackExt (MvPolynomial.C c) = psiPullback ℂ (MvPolynomial.C c) := by
        simp [psiPullbackExt, psiPullback]
      have h2 : toPolyK (MvPolynomial.C c) = Polynomial.C (algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c)) := by
        simp only [toPolyK, MvPolynomial.aeval_C]
        rw [← Polynomial.algebraMap_eq]
        exact (IsScalarTower.algebraMap_apply ℂ FptSymbols.ParamPoly (Polynomial K) c).symm
      rw [h1, h2, polyKToLGamma, Polynomial.aeval_C]
      exact (kToLGamma_algebraMap (MvPolynomial.C c)).symm
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, ih]
      congr 1
      cases i using Fin.cases with
      | zero =>
        simp [psiPullbackExt, psiCoordExt, toPolyK, Fin.cons_zero, polyKToLGamma, tParamL]
      | succ i' =>
        simp only [psiPullbackExt, psiCoordExt, toPolyK, Fin.cons_succ, MvPolynomial.aeval_X,
          polyKToLGamma, Polynomial.aeval_C]
        have hX : psiCoordPoly ℂ i' = psiPullback ℂ (MvPolynomial.X i') := by simp [psiPullback]
        rw [hX]
        exact (kToLGamma_algebraMap (MvPolynomial.X i')).symm
  let Q : Polynomial KtField :=
    ∑ k : Fin (N + 1), Polynomial.monomial k.val (algebraMap (Polynomial K) KtField (toPolyK (P k)))
  have hQne : Q ≠ 0 := by
    intro h0
    have hc : (Polynomial.lcoeff KtField k0.val) Q = 0 := by rw [h0, map_zero]
    rw [show Q = ∑ k : Fin (N + 1),
        Polynomial.monomial k.val (algebraMap (Polynomial K) KtField (toPolyK (P k))) from rfl,
      map_sum] at hc
    rw [Finset.sum_eq_single k0] at hc
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, ↓reduceIte] at hc
      have hPk0 : toPolyK (P k0) = 0 :=
        IsFractionRing.injective (Polynomial K) KtField (hc.trans (map_zero _).symm)
      have hpsi0 : algebraMap ZPoly LGamma (psiPullbackExt (P k0)) = 0 := by
        rw [htoPolyK_compat, hPk0, map_zero]
      have hpe0 : psiPullbackExt (P k0) = 0 :=
        IsFractionRing.injective ZPoly LGamma (hpsi0.trans (map_zero _).symm)
      exact hk0 (psiPullbackExt_injective (hpe0.trans (map_zero _).symm))
    · intro k _ hk
      have hne : k.val ≠ k0.val := fun h => hk (Fin.ext h)
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hne, ↓reduceIte]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  refine ⟨Q, hQne, ?_⟩
  simp only [Q, map_sum, Polynomial.aeval_monomial]
  have hsum : (∑ k : Fin (N + 1),
      (algebraMap KtField LGamma) ((algebraMap (Polynomial K) KtField) (toPolyK (P k))) *
        (algebraMap ZPoly LGamma (MvPolynomial.X j)) ^ k.val) =
      algebraMap ZPoly LGamma (∑ k : Fin (N + 1), psiPullbackExt (P k) * (MvPolynomial.X j) ^ k.val) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma]
    change polyKToLGamma (toPolyK (P k)) * _ = _
    rw [← htoPolyK_compat]
  rw [hsum, hrel, map_zero]

/-- `L_Γ` is a finite (hence separable, in char 0) field extension of `K(t)`. -/
theorem finiteDimensional_LGamma_over_Kt : FiniteDimensional KtField LGamma := by
  let S : Set LGamma := Set.range (fun j : Fin 45 => algebraMap ZPoly LGamma (MvPolynomial.X j))
  have : Finite S := Set.finite_range _
  have halg : ∀ x ∈ S, IsIntegral KtField x := by
    rintro _ ⟨j, rfl⟩
    exact (isAlgebraic_zVar_over_Kt j).isIntegral
  have : FiniteDimensional KtField (IntermediateField.adjoin KtField S) :=
    IntermediateField.finiteDimensional_adjoin halg
  have htop : IntermediateField.adjoin KtField S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors ZPoly) x
    dsimp only
    have hmem_poly : ∀ p : ZPoly, algebraMap ZPoly LGamma p ∈ IntermediateField.adjoin KtField S := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hC : algebraMap ZPoly LGamma (MvPolynomial.C c) =
            algebraMap KtField LGamma (algebraMap K KtField (algebraMap ℂ K c)) := by
          rw [← IsScalarTower.algebraMap_apply K KtField LGamma]
          have h1 : algebraMap ℂ K c = algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c) :=
            IsScalarTower.algebraMap_apply ℂ FptSymbols.ParamPoly K c
          rw [h1]
          change algebraMap ZPoly LGamma (MvPolynomial.C c) = kToLGamma (algebraMap FptSymbols.ParamPoly K (MvPolynomial.C c))
          rw [kToLGamma_algebraMap]
          simp [psiPullback]
        rw [hC]
        exact IntermediateField.algebraMap_mem _ _
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p j ih =>
        rw [map_mul]
        exact mul_mem ih (IntermediateField.subset_adjoin KtField S ⟨j, rfl⟩)
    rw [IsFractionRing.mk'_eq_div]
    exact div_mem (hmem_poly a) (hmem_poly b)
  exact Module.Finite.of_surjective
    ((IntermediateField.adjoin KtField S).val.toLinearMap)
    (fun x => ⟨⟨x, htop.symm ▸ trivial⟩, rfl⟩)

theorem ktToLGamma_algebraMap_poly (p : Polynomial K) :
    ktToLGamma (algebraMap (Polynomial K) KtField p) = polyKToLGamma p :=
  IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ p

theorem ktToLGamma_algebraMap_K (c : K) :
    ktToLGamma (algebraMap K KtField c) = algebraMap K LGamma c := by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) KtField c, ktToLGamma_algebraMap_poly]
  exact polyKToLGamma.commutes c

def O0Ring : Type := integralClosure (Polynomial K) LGamma

instance : CommRing O0Ring := inferInstanceAs (CommRing (integralClosure (Polynomial K) LGamma))
instance : IsDomain O0Ring := inferInstanceAs (IsDomain (integralClosure (Polynomial K) LGamma))
instance : Algebra (Polynomial K) O0Ring :=
  inferInstanceAs (Algebra (Polynomial K) (integralClosure (Polynomial K) LGamma))
instance : Algebra O0Ring LGamma :=
  inferInstanceAs (Algebra (integralClosure (Polynomial K) LGamma) LGamma)
instance : Algebra K O0Ring :=
  ((algebraMap (Polynomial K) O0Ring).comp (algebraMap K (Polynomial K))).toAlgebra
instance : IsScalarTower K (Polynomial K) O0Ring :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
instance : IsScalarTower (Polynomial K) O0Ring LGamma :=
  inferInstanceAs (IsScalarTower (Polynomial K) (integralClosure (Polynomial K) LGamma) LGamma)
instance : IsScalarTower K O0Ring LGamma :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) O0Ring c,
      ← IsScalarTower.algebraMap_apply (Polynomial K) O0Ring LGamma]
    exact IsScalarTower.algebraMap_apply K (Polynomial K) LGamma c
instance : IsIntegralClosure O0Ring (Polynomial K) LGamma :=
  inferInstanceAs (IsIntegralClosure (integralClosure (Polynomial K) LGamma) (Polynomial K) LGamma)

theorem o0_algebraMap_injective : Function.Injective (algebraMap O0Ring LGamma) :=
  Subtype.val_injective

open Classical in
instance : IsPrincipalIdealRing (Polynomial K) :=
  @EuclideanDomain.to_principal_ideal_domain (Polynomial K) inferInstance

instance : IsDedekindDomain (Polynomial K) :=
  IsPrincipalIdealRing.isDedekindDomain (Polynomial K)

instance : IsDedekindDomain O0Ring := by
  have : FiniteDimensional KtField LGamma := finiteDimensional_LGamma_over_Kt
  exact integralClosure.isDedekindDomain (Polynomial K) KtField LGamma

instance : Module.Finite (Polynomial K) O0Ring := by
  have : FiniteDimensional KtField LGamma := finiteDimensional_LGamma_over_Kt
  exact IsIntegralClosure.finite (Polynomial K) KtField LGamma O0Ring

instance : IsFractionRing O0Ring LGamma := by
  have : FiniteDimensional KtField LGamma := finiteDimensional_LGamma_over_Kt
  exact IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial K) KtField LGamma O0Ring

theorem tParamL_ne_zero : tParamL ≠ 0 := by
  intro h
  have hX : Polynomial.aeval (R := K) tParamL (Polynomial.X : Polynomial K) = 0 := by
    simp [h]
  exact Polynomial.X_ne_zero (tParamL_transcendental (hX.trans (map_zero _).symm))

def deltaJac : ZPoly := ((psiJac zVars).submatrix id pivCols).det

def gensC0ZPoly : Fin 8 → MvPolynomial (Fin 4) ZPoly :=
  ![polyQ2 zVars, polyCurveH zVars,
    MvPolynomial.pderiv 0 (polyQ2 zVars) * MvPolynomial.pderiv 1 (polyCurveH zVars) -
      MvPolynomial.pderiv 1 (polyQ2 zVars) * MvPolynomial.pderiv 0 (polyCurveH zVars),
    MvPolynomial.pderiv 0 (polyQ2 zVars) * MvPolynomial.pderiv 2 (polyCurveH zVars) -
      MvPolynomial.pderiv 2 (polyQ2 zVars) * MvPolynomial.pderiv 0 (polyCurveH zVars),
    MvPolynomial.pderiv 0 (polyQ2 zVars) * MvPolynomial.pderiv 3 (polyCurveH zVars) -
      MvPolynomial.pderiv 3 (polyQ2 zVars) * MvPolynomial.pderiv 0 (polyCurveH zVars),
    MvPolynomial.pderiv 1 (polyQ2 zVars) * MvPolynomial.pderiv 2 (polyCurveH zVars) -
      MvPolynomial.pderiv 2 (polyQ2 zVars) * MvPolynomial.pderiv 1 (polyCurveH zVars),
    MvPolynomial.pderiv 1 (polyQ2 zVars) * MvPolynomial.pderiv 3 (polyCurveH zVars) -
      MvPolynomial.pderiv 3 (polyQ2 zVars) * MvPolynomial.pderiv 1 (polyCurveH zVars),
    MvPolynomial.pderiv 2 (polyQ2 zVars) * MvPolynomial.pderiv 3 (polyCurveH zVars) -
      MvPolynomial.pderiv 3 (polyQ2 zVars) * MvPolynomial.pderiv 2 (polyCurveH zVars)]

/-- Generic Artinian generators `(Q2, h, 3 Q1^2, g2)` over `ℂ[z]`. -/
def gensArtZPoly : Fin 4 → MvPolynomial (Fin 4) ZPoly :=
  ![polyQ2 zVars, polyCurveH zVars, (3 : ZPoly) • (polyQ1 zVars) ^ 2, polyG2 zVars]

def vPoly (j : Fin 45) : ZPoly :=
  if h : j.val = 43 then deltaJac
  else
    -((((psiJac zVars).submatrix id pivCols).adjugate.mulVec
      (fun e : Fin 44 => psiJac zVars e ⟨43, by omega⟩))
      (if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩))

theorem pivCols_injective : Function.Injective pivCols := by decide

theorem pivCols_of_ne_43 : ∀ j : Fin 45, j.val ≠ 43 →
    pivCols (if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩) = j := by decide

theorem pivCols_idx_of_i : ∀ i : Fin 44,
    (if hlt : (pivCols i).val < 43 then (⟨(pivCols i).val, by omega⟩ : Fin 44) else ⟨43, by omega⟩) = i := by
  decide

def testPolyZ : MvPolynomial (Fin 4) ZPoly :=
  -(polyQ1 zVars) * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2) * polyCurveH vPoly

def Q2_L : MvPolynomial (Fin 4) LGamma := polyQ2 (fun j => algebraMap ZPoly LGamma (zVars j))
def h_L : MvPolynomial (Fin 4) LGamma := polyCurveH (fun j => algebraMap ZPoly LGamma (zVars j))

/-- Bundled generic smoothness, Sylvester denominators (`deltaC0`, `deltaArt`), and seed-tangent comparison. -/
structure SmoothExist1Bundle : Prop where
  genericH_deg65_homog_mem : ∀ (e : Exp), e 0 + e 1 + e 2 + e 3 = 65 →
    ∃ q : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ j : Fin 4, (q j).IsHomogeneous (65 - 5)) ∧
      MvPolynomial.monomial e (1 : K) =
        ∑ j : Fin 4, q j * MvPolynomial.pderiv j FptSymbols.genericH
  genericH_smooth : ∀ {L : Type} [Field L] [Algebra K L] (x : Fin 4 → L),
    (∀ j : Fin 4, MvPolynomial.eval x (MvPolynomial.map (algebraMap K L) (MvPolynomial.pderiv j FptSymbols.genericH)) = 0) →
    x = 0
  evalSeedZ_deltaJac_ne_zero : evalSeedZ deltaJac ≠ 0
  exists_deltaC0 :
    ∃ δ : ZPoly, evalSeedZ δ ≠ 0 ∧
      ∀ {B : Type} [CommRing B] (θ : ZPoly →+* B), IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = 21 →
          ∃ q : Fin 8 → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (21 - degs_C0 j)) ∧
            MvPolynomial.monomial e (1 : B) = ∑ j : Fin 8, q j * MvPolynomial.map θ (gensC0ZPoly j)
  exists_deltaArt :
    ∃ δ : ZPoly, evalSeedZ δ ≠ 0 ∧
      ∀ {B : Type} [CommRing B] (θ : ZPoly →+* B), IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = 37 →
          ∃ q : Fin 4 → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (37 - degs_Art j)) ∧
            MvPolynomial.monomial e (1 : B) = ∑ j : Fin 4, q j * MvPolynomial.map θ (gensArtZPoly j)
  psiJac_mulVec_vPoly : (psiJac zVars).mulVec vPoly = 0
  evalSeedZ_vPoly_eq_smul_seedTangentZ :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ j : Fin 45, evalSeedZ (vPoly j) = c * (seedTangentZ j : ℂ)
  evalSeedZ_testPolyZ_not_mem_artinian :
    MvPolynomial.map evalSeedZ testPolyZ ∉
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.map evalSeedZ (gensArtZPoly j))

end FptNormContactMap


