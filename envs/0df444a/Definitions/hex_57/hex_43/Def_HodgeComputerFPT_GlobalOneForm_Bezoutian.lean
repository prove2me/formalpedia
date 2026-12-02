-- Prove2me | Definitions.hex_57.hex_43.Def_HodgeComputerFPT_GlobalOneForm_Bezoutian
-- name    : HodgeComputerFPT_GlobalOneForm_Bezoutian
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:54:50.869601+00:00
-- url     : https://prove2.me/theorems/57436558-0ec1-5cae-b594-5b67e54d1d9a
-- title:
--   Scheja–Storch Frobenius Functional & 4-Variable Algebraic Residue Definitions
-- statement:
--   Core algebraic definitions for `FptGlobalOneForm` Parts 1–2.1: univariate and product Frobenius
--   functionals `uniMu`, `mvMu`, the Scheja–Storch linear functional `schejaStorchEta`, linear
--   coordinate changes `linChangeHom`/`linChangeEquiv`, and the 4-variable algebraic residue `algRes`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-!
# Scheja–Storch Frobenius Functional & 4-Variable Algebraic Residue Definitions

Core algebraic definitions for `FptGlobalOneForm` Parts 1–2.1: univariate and product Frobenius
functionals `uniMu`, `mvMu`, the Scheja–Storch linear functional `schejaStorchEta`, linear
coordinate changes `linChangeHom`/`linChangeEquiv`, and the 4-variable algebraic residue `algRes`.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial BigOperators

namespace FptGlobalOneForm

/-- Univariate Frobenius functional `μ₁(p)(g) = (g %ₘ p).coeff (deg p - 1)` for monic `p : F[X]`. -/
def uniMu {F : Type*} [Field F] (p : Polynomial F) : Polynomial F →ₗ[F] F where
  toFun g := (g %ₘ p).coeff (p.natDegree - 1)
  map_add' g₁ g₂ := by rw [Polynomial.add_modByMonic, Polynomial.coeff_add]
  map_smul' c g := by
    rw [Polynomial.smul_modByMonic, RingHom.id_apply]
    exact Polynomial.coeff_smul c (g %ₘ p) (p.natDegree - 1)

lemma uniMu_eq_zero_of_dvd {F : Type*} [Field F] {p : Polynomial F} (hp : p.Monic)
    {g : Polynomial F} (hg : p ∣ g) : uniMu p g = 0 := by
  change (g %ₘ p).coeff (p.natDegree - 1) = 0
  rw [Polynomial.modByMonic_eq_zero_iff_dvd hp |>.mpr hg, Polynomial.coeff_zero]

/-- Product Frobenius functional `μ_p : F[x₀..xₙ₋₁] →ₗ[F] F` sending `monomial m c` to
`c * ∏ i, uniMu (p i) (X ^ m i)`. Vanishes on `(p₀(X₀), …, pₙ₋₁(Xₙ₋₁))`! -/
def mvMu {F : Type*} [Field F] {n : ℕ} (p : Fin n → Polynomial F) :
    MvPolynomial (Fin n) F →ₗ[F] F where
  toFun g := ∑ m ∈ g.support, g.coeff m * ∏ i : Fin n, uniMu (p i) (Polynomial.X ^ m i)
  map_add' g₁ g₂ := by
    classical
    let S := g₁.support ∪ g₂.support
    have h12 : (g₁ + g₂).support ⊆ S := MvPolynomial.support_add
    have h1 : g₁.support ⊆ S := Finset.subset_union_left
    have h2 : g₂.support ⊆ S := Finset.subset_union_right
    rw [Finset.sum_subset h12 (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      Finset.sum_subset h1 (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      Finset.sum_subset h2 (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_add, add_mul]
  map_smul' r g := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul]
    have hsub : (r • g).support ⊆ g.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_smul, smul_eq_mul] at hm
      exact right_ne_zero_of_mul hm
    rw [Finset.sum_subset hsub (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

lemma mvMu_monomial {F : Type*} [Field F] {n : ℕ} (p : Fin n → Polynomial F)
    (m : Fin n →₀ ℕ) (c : F) :
    mvMu p (MvPolynomial.monomial m c) = c * ∏ i : Fin n, uniMu (p i) (Polynomial.X ^ m i) := by
  classical
  change ∑ e ∈ (MvPolynomial.monomial m c).support, _ = _
  rw [Finset.sum_subset MvPolynomial.support_monomial_subset
    (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]),
    Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]

/-- Multiplicativity of `mvMu p` on a product of univariate polynomials in distinct coordinates! -/
lemma mvMu_prod_univar {F : Type*} [Field F] {n : ℕ} (p : Fin n → Polynomial F)
    (q : Fin n → Polynomial F) :
    mvMu p (∏ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (q i)) =
      ∏ i : Fin n, uniMu (p i) (q i) := by
  classical
  have hexp : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) F) (q i) =
      ∑ k ∈ (q i).support, MvPolynomial.C ((q i).coeff k) * MvPolynomial.X i ^ k := by
    intro i
    conv_lhs => rw [Polynomial.as_sum_support (q i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl
  simp_rw [hexp]
  rw [Finset.prod_univ_sum, map_sum]
  have hR : ∏ i : Fin n, uniMu (p i) (q i) =
      ∑ f ∈ Fintype.piFinset (fun i => (q i).support),
        ∏ i : Fin n, (q i).coeff (f i) * uniMu (p i) (Polynomial.X ^ f i) := by
    have hq_mu : ∀ i : Fin n, uniMu (p i) (q i) =
        ∑ k ∈ (q i).support, (q i).coeff k * uniMu (p i) (Polynomial.X ^ k) := by
      intro i
      conv_lhs => rw [Polynomial.as_sum_support (q i)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    simp_rw [hq_mu]
    exact Finset.prod_univ_sum (t := fun i => (q i).support)
      (f := fun i k => (q i).coeff k * uniMu (p i) (Polynomial.X ^ k))
  rw [hR]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hprod_mon : ∏ i : Fin n, MvPolynomial.C ((q i).coeff (f i)) * (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (f i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) (∏ i : Fin n, (q i).coeff (f i)) := by
    rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod_of_support_subset (Finsupp.equivFunOnFinite.symm f) (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rfl
  rw [hprod_mon, mvMu_monomial, Finset.prod_mul_distrib]
  rfl

/-- `mvMu p` vanishes on `g * p_i(X_i)` for EVERY `g : F[x]` and EVERY `i : Fin n`! -/
lemma mvMu_mul_univar_eq_zero {F : Type*} [Field F] {n : ℕ} {p : Fin n → Polynomial F}
    (hp : ∀ i, (p i).Monic) (i₀ : Fin n) (g : MvPolynomial (Fin n) F) :
    mvMu p (g * Polynomial.aeval (MvPolynomial.X i₀) (p i₀)) = 0 := by
  classical
  induction g using MvPolynomial.induction_on' with
  | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  | monomial m c =>
    rw [MvPolynomial.monomial_eq, mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul]
    suffices h0 : mvMu p ((m.prod fun i k => (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ k) *
        Polynomial.aeval (MvPolynomial.X i₀) (p i₀)) = 0 by rw [h0, smul_zero]
    let q : Fin n → Polynomial F := fun i =>
      if i = i₀ then Polynomial.X ^ m i * p i₀ else Polynomial.X ^ m i
    have hprod : (m.prod fun i k => (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ k) *
        Polynomial.aeval (MvPolynomial.X i₀) (p i₀) =
        ∏ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (q i) := by
      rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.prod_erase_mul Finset.univ (fun i => Polynomial.aeval (MvPolynomial.X i) (q i)) (Finset.mem_univ i₀),
        mul_assoc]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [q, hne]
      · simp [q]
    rw [hprod, mvMu_prod_univar]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp only [q, ↓reduceIte]
    exact uniMu_eq_zero_of_dvd (hp i₀) ⟨Polynomial.X ^ m i₀, mul_comm _ _⟩

/-- The Scheja–Storch Frobenius linear functional `η : A →ₗ[F] F`, defined on `g mod (f)` by
`η(ḡ) = mvMu p (g * U.det)`. Well-defined by Cramer's rule `U.det * f_k = ∑_i (adj U)_{k,i} p_i(X_i)`! -/
def schejaStorchEta {F : Type*} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j) :
    (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) →ₗ[F] F :=
  Submodule.liftQ ((Ideal.span (Set.range f)).restrictScalars F)
    ((mvMu p).comp (LinearMap.mulRight F U.det)) fun g hg => by
      change mvMu p (g * U.det) = 0
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_range_iff_exists_fun] at hg
      obtain ⟨c, rfl⟩ := hg
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hcramer : f k * U.det = ∑ i : Fin n, U.adjugate k i * Polynomial.aeval (MvPolynomial.X i) (p i) := by
        simp_rw [hU, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hmat : ∀ j : Fin n, ∑ i : Fin n, U.adjugate k i * U i j =
            if k = j then U.det else 0 := by
          intro j
          have h1 := congrFun (congrFun (Matrix.adjugate_mul U) k) j
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1
          by_cases hkj : k = j
          · simp [hkj] at h1 ⊢; exact h1
          · simp [hkj] at h1 ⊢; exact h1
        have hstep : ∑ j : Fin n, ∑ i : Fin n, U.adjugate k i * (U i j * f j) =
            ∑ j : Fin n, (∑ i : Fin n, U.adjugate k i * U i j) * f j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hstep]
        simp_rw [hmat]
        rw [Finset.sum_eq_single k]
        · simp [mul_comm]
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [mul_assoc, hcramer, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← mul_assoc]
      exact mvMu_mul_univar_eq_zero hp i _

@[simp]
lemma schejaStorchEta_mk {F : Type*} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    (g : MvPolynomial (Fin n) F) :
    schejaStorchEta hp U hU (Ideal.Quotient.mk (Ideal.span (Set.range f)) g) = mvMu p (g * U.det) :=
  rfl

/-- Invertible linear change of variables `X_i ↦ ∑_j M_{ij} X_j` on `F[X₀, …, Xₙ₋₁]`. -/
def linChangeHom {F : Type*} [CommRing F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval (fun i : Fin n => ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j)

lemma linChangeHom_X {F : Type*} [CommRing F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    linChangeHom M (MvPolynomial.X i) = ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j :=
  MvPolynomial.aeval_X _ i

lemma linChangeHom_C {F : Type*} [CommRing F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (c : F) :
    linChangeHom M (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.aeval_C _ c

lemma linChangeHom_comp {F : Type*} [CommRing F] {n : ℕ} (M N : Matrix (Fin n) (Fin n) F) :
    (linChangeHom N).comp (linChangeHom M) = linChangeHom (M * N) := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, linChangeHom_X, map_sum, map_mul, linChangeHom_C,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]

lemma linChangeHom_one {F : Type*} [CommRing F] {n : ℕ} :
    linChangeHom (1 : Matrix (Fin n) (Fin n) F) = AlgHom.id F (MvPolynomial (Fin n) F) := by
  apply MvPolynomial.algHom_ext; intro i
  rw [linChangeHom_X, AlgHom.id_apply, Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq]
  · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `GL_n(F)` algebra equivalence `MvPolynomial (Fin n) F ≃ₐ[F] MvPolynomial (Fin n) F` for `IsUnit M.det`. -/
def linChangeEquiv {F : Type*} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (hM : IsUnit M.det) : MvPolynomial (Fin n) F ≃ₐ[F] MvPolynomial (Fin n) F :=
  AlgEquiv.ofAlgHom (linChangeHom M) (linChangeHom M⁻¹)
    (by rw [linChangeHom_comp, Matrix.nonsing_inv_mul M hM, linChangeHom_one])
    (by rw [linChangeHom_comp, Matrix.mul_nonsing_inv M hM, linChangeHom_one])

/-! ### 2.1 Four-Variable Algebraic Residue `algRes` & Immediate Corollaries -/

/-- **4-Variable Algebraic Residue `algRes N A F`** over ANY commutative ring `R`, definitionally
identical to `FptResidueLaw.algRes`: `(F * det A).coeff (N - 1, N - 1, N - 1, N - 1)`. -/
def algRes {R : Type*} [CommRing R] (N : ℕ)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R))
    (F : MvPolynomial (Fin 4) R) : R :=
  (F * A.det).coeff (Finsupp.equivFunOnFinite.symm fun _ => N - 1)

lemma algRes_add {R : Type*} [CommRing R] (N : ℕ)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R)) (F G : MvPolynomial (Fin 4) R) :
    algRes N A (F + G) = algRes N A F + algRes N A G := by
  unfold algRes
  rw [add_mul]
  exact MvPolynomial.coeff_add _ _ _

lemma algRes_smul {R : Type*} [CommRing R] (N : ℕ)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R)) (r : R) (F : MvPolynomial (Fin 4) R) :
    algRes N A (r • F) = r * algRes N A F := by
  unfold algRes
  rw [smul_mul_assoc, MvPolynomial.coeff_smul, smul_eq_mul]

lemma algRes_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R)) (F : MvPolynomial (Fin 4) R) :
    φ (algRes N A F) = algRes N (A.map (MvPolynomial.map φ)) (MvPolynomial.map φ F) := by
  unfold algRes
  rw [← MvPolynomial.coeff_map, map_mul, RingHom.map_det]
  rfl

/-- Bundled Scheja–Storch trace, reducedness, nondegeneracy, independence, and `algRes` theorems. -/
structure GlobalOneFormBezoutianBundle.{u} : Prop where
  finiteDimensional_quot_of_monic_univar : ∀ {F : Type u} [Field F] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) F)}
    {p : Fin n → Polynomial F} (_hp : ∀ i, (p i).Monic)
    (_hmem : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) ∈ I),
    FiniteDimensional F (MvPolynomial (Fin n) F ⧸ I)
  schejaStorch_trace_mul_inv_eq : ∀ {F : Type u} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p : Fin n → Polynomial F} (hp : ∀ i, (p i).Monic) (_hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    {Jinv : MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)}
    (_hJinv : Jinv * Ideal.Quotient.mk (Ideal.span (Set.range f))
      (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det = 1)
    (x : MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)),
    Algebra.trace F (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) (x * Jinv) =
      schejaStorchEta hp U hU x
  schejaStorch_isReduced : ∀ {F : Type u} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p : Fin n → Polynomial F} (_hp : ∀ i, (p i).Monic) (_hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (_hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    (_hJunit : IsUnit (Ideal.Quotient.mk (Ideal.span (Set.range f))
      (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det)),
    IsReduced (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f))
  schejaStorch_homog_socle_ne_zero : ∀ {F : Type u} [Field F] {n N : ℕ} (_hN : 1 ≤ N)
    {d : Fin n → ℕ} (_hd : ∀ j, d j ≤ N) (_hsum_ge : n ≤ ∑ j : Fin n, d j)
    {f : Fin n → MvPolynomial (Fin n) F}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (_hA : ∀ i : Fin n, (MvPolynomial.X i) ^ N = ∑ j : Fin n, A i j * f j)
    (_hA_hom : ∀ i j : Fin n, (A i j).IsHomogeneous (N - d j))
    {Fsoc : MvPolynomial (Fin n) F} (_hFhom : Fsoc.IsHomogeneous ((∑ j : Fin n, d j) - n))
    (_hFnot : Fsoc ∉ Ideal.span (Set.range f)),
    (Fsoc * A.det).coeff (Finsupp.equivFunOnFinite.symm fun _ => N - 1) ≠ 0
  schejaStorchEta_indep : ∀ {F : Type u} [Field F] {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) F}
    {p p' : Fin n → Polynomial F}
    (hp : ∀ i, (p i).Monic) (_hpos : ∀ i, 0 < (p i).natDegree)
    (U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p i) = ∑ j : Fin n, U i j * f j)
    (hp' : ∀ i, (p' i).Monic) (_hpos' : ∀ i, 0 < (p' i).natDegree)
    (U' : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F))
    (hU' : ∀ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (p' i) = ∑ j : Fin n, U' i j * f j),
    schejaStorchEta hp' U' hU' = schejaStorchEta hp U hU
  algRes_eq_schejaStorchEta : ∀ {F : Type u} [Field F] {N : ℕ} (_hN : 1 ≤ N)
    {f : Fin 4 → MvPolynomial (Fin 4) F}
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) F))
    (hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j)
    (g : MvPolynomial (Fin 4) F),
    algRes N A g = schejaStorchEta (p := fun _ : Fin 4 => (Polynomial.X ^ N : Polynomial F))
      (fun _ => Polynomial.monic_X_pow N) A
      (fun i => by simp only [map_pow, Polynomial.aeval_X]; exact hA i)
      (Ideal.Quotient.mk (Ideal.span (Set.range f)) g)
  algRes_gl_equiv : ∀ {F : Type u} [Field F] (M : Matrix (Fin 4) (Fin 4) F) (_hM : IsUnit M.det)
    {N N' : ℕ} (_hN : 1 ≤ N) (_hN' : 1 ≤ N')
    {f : Fin 4 → MvPolynomial (Fin 4) F}
    (A A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) F))
    (_hA : ∀ i : Fin 4, (MvPolynomial.X i) ^ N = ∑ j : Fin 4, A i j * f j)
    (_hA' : ∀ i : Fin 4, (MvPolynomial.X i) ^ N' = ∑ j : Fin 4, A' i j * linChangeHom M (f j))
    (P : MvPolynomial (Fin 4) F),
    M.det * algRes N' A' (linChangeHom M P) = algRes N A P

end FptGlobalOneForm


