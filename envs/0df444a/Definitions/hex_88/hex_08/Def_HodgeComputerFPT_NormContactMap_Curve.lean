-- Prove2me | Definitions.hex_88.hex_08.Def_HodgeComputerFPT_NormContactMap_Curve
-- name    : HodgeComputerFPT_NormContactMap_Curve
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:12:08.409794+00:00
-- url     : https://prove2.me/theorems/8808c1d2-83a6-5ce4-b579-7587ea08d313
-- title:
--   HodgeComputer definitions: NormContactMap Curve
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_NormContactMap_Curve` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactMap.lean

import Definitions.hex_c2.hex_3e.Def_HodgeComputerFPT_NormContactMap_Threefold

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

section CurveOverK

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
open scoped TensorProduct

/-- Type-wrapper copy of `L_Γ` carrying the `K[t⁻¹]`-algebra structure without any diamond. -/
def LGammaInf : Type := LGamma

instance : Field LGammaInf := inferInstanceAs (Field LGamma)

/-- Canonical ring equivalence `LGamma ≃+* LGammaInf`. -/
def lGammaEquivInf : LGamma ≃+* LGammaInf := RingEquiv.refl LGamma

instance : Algebra K LGammaInf := (lGammaEquivInf.toRingHom.comp kToLGamma).toAlgebra

/-- `K[X] →ₐ[K] LGammaInf` sending `X ↦ t⁻¹`. -/
def polyKInfToLGammaInf : Polynomial K →ₐ[K] LGammaInf :=
  Polynomial.aeval (lGammaEquivInf tParamL⁻¹)

instance : Algebra (Polynomial K) LGammaInf := polyKInfToLGammaInf.toRingHom.toAlgebra
instance : IsScalarTower K (Polynomial K) LGammaInf :=
  IsScalarTower.of_algebraMap_eq fun c => (polyKInfToLGammaInf.commutes c).symm

/-- `t⁻¹` is transcendental over `K`. -/
theorem tParamL_inv_transcendental :
    Function.Injective (Polynomial.aeval (R := K) (lGammaEquivInf tParamL⁻¹)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hpne
  -- Multiply `p(t⁻¹) = 0` by `t^(p.natDegree)` to get `p.reverse(t) = 0`:
  let N := p.natDegree
  let q : Polynomial K := ∑ i ∈ Finset.range (N + 1), Polynomial.monomial (N - i) (p.coeff i)
  have hq_eval : Polynomial.aeval (R := K) tParamL q = 0 := by
    have hmul : tParamL ^ N * (lGammaEquivInf.symm (Polynomial.aeval (R := K) (lGammaEquivInf tParamL⁻¹) p)) = 0 := by
      rw [hp, map_zero, mul_zero]
    have hsum_eq : Polynomial.aeval (R := K) tParamL q =
        tParamL ^ N * (lGammaEquivInf.symm (Polynomial.aeval (R := K) (lGammaEquivInf tParamL⁻¹) p)) := by
      rw [Polynomial.as_sum_range_C_mul_X_pow p]
      simp only [q, map_sum, Polynomial.aeval_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hinv : tParamL ^ N * (tParamL⁻¹) ^ i = tParamL ^ (N - i) := by
        rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero i tParamL_ne_zero),
          ← pow_add, Nat.sub_add_cancel hiN]
      change algebraMap K LGamma (p.coeff i) * tParamL ^ (N - i) =
        tParamL ^ N * (algebraMap K LGamma (p.coeff i) * tParamL⁻¹ ^ i)
      rw [← hinv]; ring
    rw [hsum_eq, hmul]
  have hq0 : q = 0 := tParamL_transcendental (hq_eval.trans (map_zero _).symm)
  have hc0 : q.coeff 0 = 0 := by rw [hq0, Polynomial.coeff_zero]
  have hlead : q.coeff 0 = p.coeff N := by
    have h1 : (Polynomial.lcoeff K 0) q =
        ∑ i ∈ Finset.range (N + 1), (Polynomial.lcoeff K 0) (Polynomial.monomial (N - i) (p.coeff i)) :=
      map_sum _ _ _
    rw [Polynomial.lcoeff_apply] at h1
    rw [h1, Finset.sum_eq_single N]
    · simp [Polynomial.lcoeff_apply]
    · intro i hi hne
      have hiN : i < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      have hpos : N - i ≠ 0 := by omega
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hpos]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self N))).elim
  rw [hlead] at hc0
  exact Polynomial.leadingCoeff_ne_zero.mpr hpne hc0

/-- Field embedding `K(t) ↪ LGammaInf` sending `t ↦ t⁻¹`. -/
def ktToLGammaInf : KtField →+* LGammaInf :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial K)) (g := polyKInfToLGammaInf.toRingHom)
    (fun ⟨p, hp⟩ => by
      have hpne : p ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hp
      exact isUnit_iff_ne_zero.mpr (fun h0 => hpne (tParamL_inv_transcendental (h0.trans (map_zero _).symm))))

instance : Algebra KtField LGammaInf := ktToLGammaInf.toAlgebra
instance : IsScalarTower (Polynomial K) KtField LGammaInf :=
  IsScalarTower.of_algebraMap_eq fun p =>
    (IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ p).symm

def ktInvHom : KtField →+* KtField :=
  let g : Polynomial K →+* KtField :=
    (Polynomial.aeval (R := K) (algebraMap (Polynomial K) KtField Polynomial.X)⁻¹).toRingHom
  have hX : ktToLGamma (algebraMap (Polynomial K) KtField Polynomial.X)⁻¹ = tParamL⁻¹ := by
    rw [map_inv₀, ktToLGamma_algebraMap_poly]
    congr 1; exact Polynomial.aeval_X _
  have hcomp : ∀ p : Polynomial K, ktToLGamma (g p) = lGammaEquivInf.symm (polyKInfToLGammaInf p) := by
    intro p
    induction p using Polynomial.induction_on with
    | C c =>
      simp only [g, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C, polyKInfToLGammaInf]
      exact ktToLGamma_algebraMap_K c
    | add u v hu hv => simp only [map_add, hu, hv]
    | monomial n c _ =>
      simp only [g, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, polyKInfToLGammaInf]
      rw [hX, ktToLGamma_algebraMap_K c]
      rfl
  have hg_inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h0 := hcomp p
    rw [hp, map_zero] at h0
    have h1 : polyKInfToLGammaInf p = 0 :=
      lGammaEquivInf.symm.injective (h0.symm.trans (map_zero _).symm)
    exact tParamL_inv_transcendental (h1.trans (map_zero _).symm)
  IsLocalization.lift (M := nonZeroDivisors (Polynomial K)) (S := KtField) (g := g) (fun ⟨p, hp⟩ => by
    have hpne : p ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hp
    exact isUnit_iff_ne_zero.mpr (fun h0 => hpne (hg_inj (h0.trans (map_zero _).symm))))

private theorem ktToLGammaInf_algebraMap_poly (p : Polynomial K) :
    ktToLGammaInf (algebraMap (Polynomial K) KtField p) = polyKInfToLGammaInf p :=
  IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ p

theorem ktToLGamma_comp_ktInvHom (u : KtField) :
    lGammaEquivInf (ktToLGamma (ktInvHom u)) = ktToLGammaInf u := by
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) u
  dsimp only
  have hX : lGammaEquivInf (ktToLGamma (algebraMap (Polynomial K) KtField Polynomial.X)⁻¹) =
      lGammaEquivInf tParamL⁻¹ := by
    congr 1; rw [map_inv₀, ktToLGamma_algebraMap_poly]; congr 1; exact Polynomial.aeval_X _
  have hpoly : ∀ f : Polynomial K,
      lGammaEquivInf (ktToLGamma (ktInvHom (algebraMap (Polynomial K) KtField f))) =
        polyKInfToLGammaInf f := by
    intro f
    rw [show ktInvHom (algebraMap (Polynomial K) KtField f) =
        Polynomial.aeval (R := K) (algebraMap (Polynomial K) KtField Polynomial.X)⁻¹ f from
      IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ f]
    induction f using Polynomial.induction_on with
    | C c =>
      simp only [Polynomial.aeval_C, polyKInfToLGammaInf]
      rw [ktToLGamma_algebraMap_K c]; rfl
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n c _ =>
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, polyKInfToLGammaInf]
      rw [hX, ktToLGamma_algebraMap_K c]; rfl
  have hqne : polyKInfToLGammaInf q.1 ≠ 0 := fun h0 =>
    mem_nonZeroDivisors_iff_ne_zero.mp q.2 (tParamL_inv_transcendental (h0.trans (map_zero _).symm))
  apply mul_left_cancel₀ hqne
  have hspec := IsLocalization.mk'_spec' KtField p q
  have hL := congrArg (fun z => lGammaEquivInf (ktToLGamma (ktInvHom z))) hspec
  have hR := congrArg ktToLGammaInf hspec
  simp only [map_mul] at hL hR
  rw [hpoly q.1, hpoly p] at hL
  rw [ktToLGammaInf_algebraMap_poly q.1, ktToLGammaInf_algebraMap_poly p] at hR
  rw [hL, hR]

theorem ktInvHom_involutive (u : KtField) : ktInvHom (ktInvHom u) = u := by
  apply (ktToLGamma : KtField →+* LGamma).injective
  apply lGammaEquivInf.injective
  rw [ktToLGamma_comp_ktInvHom]
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) u
  dsimp only
  have hX : ktToLGammaInf (algebraMap (Polynomial K) KtField Polynomial.X)⁻¹ = lGammaEquivInf tParamL := by
    rw [map_inv₀, ktToLGammaInf_algebraMap_poly]
    have h1 : polyKInfToLGammaInf Polynomial.X = lGammaEquivInf tParamL⁻¹ := Polynomial.aeval_X _
    rw [h1]; exact inv_inv _
  have hC : ∀ c : K, ktToLGammaInf (algebraMap K KtField c) = lGammaEquivInf (algebraMap K LGamma c) := fun c => by
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) KtField c, ktToLGammaInf_algebraMap_poly]
    exact polyKInfToLGammaInf.commutes c
  have hpoly : ∀ f : Polynomial K,
      ktToLGammaInf (ktInvHom (algebraMap (Polynomial K) KtField f)) =
        lGammaEquivInf (polyKToLGamma f) := by
    intro f
    rw [show ktInvHom (algebraMap (Polynomial K) KtField f) =
        Polynomial.aeval (R := K) (algebraMap (Polynomial K) KtField Polynomial.X)⁻¹ f from
      IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial K)) _ f]
    induction f using Polynomial.induction_on with
    | C c =>
      simp only [Polynomial.aeval_C, polyKToLGamma]
      exact hC c
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n c _ =>
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, polyKToLGamma]
      rw [hX, hC c]
  have hqne : lGammaEquivInf (polyKToLGamma q.1) ≠ 0 := fun h0 =>
    mem_nonZeroDivisors_iff_ne_zero.mp q.2
      (tParamL_transcendental (lGammaEquivInf.injective (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  apply mul_left_cancel₀ hqne
  have hspec := IsLocalization.mk'_spec' KtField p q
  have hL := congrArg (fun z => ktToLGammaInf (ktInvHom z)) hspec
  have hR := congrArg (fun z => lGammaEquivInf (ktToLGamma z)) hspec
  simp only [map_mul] at hL hR
  rw [hpoly q.1, hpoly p] at hL
  rw [ktToLGamma_algebraMap_poly q.1, ktToLGamma_algebraMap_poly p] at hR
  rw [hL, hR]

theorem finiteDimensional_LGammaInf_over_Kt : FiniteDimensional KtField LGammaInf := by
  classical
  have : FiniteDimensional KtField LGamma := finiteDimensional_LGamma_over_Kt
  have hfg : (⊤ : Submodule KtField LGamma).FG := Module.Finite.fg_top
  obtain ⟨B, hB⟩ := hfg
  refine ⟨⟨B.image lGammaEquivInf, ?_⟩⟩
  rw [eq_top_iff]
  intro y _
  have hy0 : lGammaEquivInf.symm y ∈ Submodule.span KtField (B : Set LGamma) := by
    rw [hB]; trivial
  have hmem : lGammaEquivInf (lGammaEquivInf.symm y) ∈ Submodule.span KtField ((B.image lGammaEquivInf : Finset LGammaInf) : Set LGammaInf) := by
    refine Submodule.span_induction
      (p := fun x _ => lGammaEquivInf x ∈ Submodule.span KtField ((B.image lGammaEquivInf : Finset LGammaInf) : Set LGammaInf))
      ?_ ?_ ?_ ?_ hy0
    · intro x hx
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    · rw [map_zero]; exact zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
    · intro u x _ hx
      have hsm : lGammaEquivInf (u • x) = (ktInvHom u) • lGammaEquivInf x := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        have := ktToLGamma_comp_ktInvHom (ktInvHom u)
        rw [ktInvHom_involutive] at this
        exact this
      rw [hsm]
      exact Submodule.smul_mem _ _ hx
  simpa using hmem

/-- Integral closure of `K[t⁻¹]` in `LGammaInf` (opaque `def` wrapper, Dedekind domain). -/
def OInfRing : Type := integralClosure (Polynomial K) LGammaInf

instance : CommRing OInfRing := inferInstanceAs (CommRing (integralClosure (Polynomial K) LGammaInf))
instance : IsDomain OInfRing := inferInstanceAs (IsDomain (integralClosure (Polynomial K) LGammaInf))
instance : Algebra (Polynomial K) OInfRing :=
  inferInstanceAs (Algebra (Polynomial K) (integralClosure (Polynomial K) LGammaInf))
instance : Algebra OInfRing LGammaInf :=
  inferInstanceAs (Algebra (integralClosure (Polynomial K) LGammaInf) LGammaInf)
instance : Algebra K OInfRing :=
  ((algebraMap (Polynomial K) OInfRing).comp (algebraMap K (Polynomial K))).toAlgebra
instance : IsScalarTower K (Polynomial K) OInfRing :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
instance : IsScalarTower (Polynomial K) OInfRing LGammaInf :=
  inferInstanceAs (IsScalarTower (Polynomial K) (integralClosure (Polynomial K) LGammaInf) LGammaInf)
instance : IsScalarTower K OInfRing LGammaInf :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) OInfRing c,
      ← IsScalarTower.algebraMap_apply (Polynomial K) OInfRing LGammaInf]
    exact IsScalarTower.algebraMap_apply K (Polynomial K) LGammaInf c
instance : IsIntegralClosure OInfRing (Polynomial K) LGammaInf :=
  inferInstanceAs (IsIntegralClosure (integralClosure (Polynomial K) LGammaInf) (Polynomial K) LGammaInf)

theorem oInf_algebraMap_injective : Function.Injective (algebraMap OInfRing LGammaInf) :=
  Subtype.val_injective

instance : IsDedekindDomain OInfRing := by
  classical
  have : FiniteDimensional KtField LGammaInf := finiteDimensional_LGammaInf_over_Kt
  exact integralClosure.isDedekindDomain (Polynomial K) KtField LGammaInf

instance : Module.Finite (Polynomial K) OInfRing := by
  classical
  have : FiniteDimensional KtField LGammaInf := finiteDimensional_LGammaInf_over_Kt
  exact IsIntegralClosure.finite (Polynomial K) KtField LGammaInf OInfRing

instance : IsFractionRing OInfRing LGammaInf := by
  classical
  have : FiniteDimensional KtField LGammaInf := finiteDimensional_LGammaInf_over_Kt
  exact IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial K) KtField LGammaInf OInfRing

/-- Coordinate `t ∈ O0Ring` and `t⁻¹ ∈ OInfRing`. -/
def tO0 : O0Ring := algebraMap (Polynomial K) O0Ring Polynomial.X
def tOInf : OInfRing := algebraMap (Polynomial K) OInfRing Polynomial.X

theorem algebraMap_tO0 : algebraMap O0Ring LGamma tO0 = tParamL := by
  rw [tO0, ← IsScalarTower.algebraMap_apply (Polynomial K) O0Ring LGamma]
  exact Polynomial.aeval_X _

theorem algebraMap_tOInf : algebraMap OInfRing LGammaInf tOInf = lGammaEquivInf tParamL⁻¹ := by
  rw [tOInf, ← IsScalarTower.algebraMap_apply (Polynomial K) OInfRing LGammaInf]
  exact Polynomial.aeval_X _

theorem tO0_ne_zero : tO0 ≠ 0 :=
  fun h0 => tParamL_ne_zero (by rw [← algebraMap_tO0, h0, map_zero])

theorem tOInf_ne_zero : tOInf ≠ 0 :=
  fun h0 => inv_ne_zero tParamL_ne_zero (lGammaEquivInf.injective (by
    rw [← algebraMap_tOInf, h0, map_zero, map_zero]))

/-- Every `x ∈ O0Ring` becomes integral over `K[t⁻¹]` after multiplying by a power of `t⁻¹`. -/
theorem exists_pow_tInv_mul_mem_OInf (x : O0Ring) :
    ∃ (N : ℕ) (y : OInfRing),
      lGammaEquivInf (tParamL⁻¹ ^ N * algebraMap O0Ring LGamma x) = algebraMap OInfRing LGammaInf y := by
  have hx_int : IsIntegral (Polynomial K) (algebraMap O0Ring LGamma x) := x.2
  obtain ⟨P, hPmon, hPx⟩ := hx_int
  let d := P.natDegree
  let M : ℕ := (Finset.range d).sup (fun i => (P.coeff i).natDegree) + 1
  -- Construct monic `Q ∈ K[t⁻¹][Y]` satisfied by `t^(-M) * x`:
  have hshift : ∀ (i : ℕ), i < d → ∃ q : Polynomial K,
      polyKInfToLGammaInf q =
        lGammaEquivInf (tParamL⁻¹ ^ (M * (d - i)) * polyKToLGamma (P.coeff i)) := by
    intro i hi
    have hdeg_le : (P.coeff i).natDegree ≤ M * (d - i) := by
      have h1 : (P.coeff i).natDegree ≤ (Finset.range d).sup (fun j => (P.coeff j).natDegree) :=
        Finset.le_sup (f := fun j => (P.coeff j).natDegree) (Finset.mem_range.mpr hi)
      have hM : (P.coeff i).natDegree ≤ M := Nat.le_succ_of_le h1
      have h2 : 1 ≤ d - i := by omega
      calc
        (P.coeff i).natDegree ≤ M := hM
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * (d - i) := Nat.mul_le_mul_left M h2
    let f := P.coeff i
    let E := M * (d - i)
    refine ⟨∑ j ∈ Finset.range (f.natDegree + 1), Polynomial.monomial (E - j) (f.coeff j), ?_⟩
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow (P.coeff i)]
    simp only [map_sum, Polynomial.aeval_monomial, map_mul, map_pow, polyKInfToLGammaInf,
      polyKToLGamma, Polynomial.aeval_C, Polynomial.aeval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjE : j ≤ E := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hdeg_le
    have hpow : tParamL⁻¹ ^ E * tParamL ^ j = tParamL⁻¹ ^ (E - j) := by
      apply mul_left_cancel₀ (pow_ne_zero E tParamL_ne_zero)
      have h1 : tParamL ^ E * tParamL⁻¹ ^ E = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ tParamL_ne_zero, one_pow]
      have h2 : tParamL ^ E * tParamL⁻¹ ^ (E - j) = tParamL ^ j := by
        conv_lhs => arg 1; rw [show E = j + (E - j) by omega]
        rw [pow_add, mul_assoc, ← mul_pow,
          mul_inv_cancel₀ tParamL_ne_zero, one_pow, mul_one]
      rw [← mul_assoc, h1, one_mul, h2]
    change algebraMap K LGammaInf (f.coeff j) * (lGammaEquivInf tParamL⁻¹) ^ (E - j) =
      lGammaEquivInf (tParamL⁻¹ ^ E * (algebraMap K LGamma (f.coeff j) * tParamL ^ j))
    rw [map_mul, map_mul, ← map_pow, ← hpow, map_mul]
    have hK : algebraMap K LGammaInf (f.coeff j) = lGammaEquivInf (algebraMap K LGamma (f.coeff j)) := rfl
    rw [hK]; ring
  let qCoeff : ℕ → Polynomial K := fun i =>
    if h : i < d then Classical.choose (hshift i h) else 0
  let Q : Polynomial (Polynomial K) :=
    Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.monomial i (qCoeff i)
  have hQmon : Q.Monic := by
    have hlt : (∑ i ∈ Finset.range d, Polynomial.monomial i (qCoeff i)).degree < (Polynomial.X ^ d : Polynomial (Polynomial K)).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi =>
        lt_of_le_of_lt (Polynomial.degree_monomial_le i (qCoeff i)) (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    exact (Polynomial.monic_X_pow d).add_of_left hlt
  have hQeval : Polynomial.aeval (lGammaEquivInf (tParamL⁻¹ ^ M * algebraMap O0Ring LGamma x)) Q = 0 := by
    have hP0 : (algebraMap O0Ring LGamma x) ^ d +
        ∑ i ∈ Finset.range d, polyKToLGamma (P.coeff i) * (algebraMap O0Ring LGamma x) ^ i = 0 := by
      have hsum := Polynomial.as_sum_range_C_mul_X_pow P
      have hev := congrArg (Polynomial.aeval (algebraMap O0Ring LGamma x)) hsum
      have hPx' : Polynomial.aeval (algebraMap O0Ring LGamma x) P = 0 := hPx
      simp only [hPx', Finset.sum_range_succ, hPmon.coeff_natDegree, map_add, map_sum, map_mul,
        map_one, one_mul, map_pow, Polynomial.aeval_X] at hev
      have hterms : ∑ i ∈ Finset.range d,
          Polynomial.aeval (algebraMap O0Ring LGamma x) (Polynomial.C (P.coeff i)) *
            (algebraMap O0Ring LGamma x) ^ i =
          ∑ i ∈ Finset.range d, polyKToLGamma (P.coeff i) * (algebraMap O0Ring LGamma x) ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.aeval_C]; rfl
      rw [hterms, add_comm] at hev
      exact hev.symm
    simp only [Q, map_add, map_pow, map_sum, Polynomial.aeval_X, Polynomial.aeval_monomial]
    have hterms : ∑ i ∈ Finset.range d,
        algebraMap (Polynomial K) LGammaInf (qCoeff i) *
          (lGammaEquivInf (tParamL⁻¹ ^ M * algebraMap O0Ring LGamma x)) ^ i =
        lGammaEquivInf (tParamL⁻¹ ^ (M * d) *
          ∑ i ∈ Finset.range d, polyKToLGamma (P.coeff i) * (algebraMap O0Ring LGamma x) ^ i) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i < d := Finset.mem_range.mp hi
      simp only [qCoeff, hid, ↓reduceDIte]
      have hspec : polyKInfToLGammaInf (Classical.choose (hshift i hid)) =
          lGammaEquivInf (tParamL⁻¹ ^ (M * (d - i)) * polyKToLGamma (P.coeff i)) :=
        Classical.choose_spec (hshift i hid)
      change polyKInfToLGammaInf (Classical.choose (hshift i hid)) * _ = _
      rw [hspec, ← map_pow, ← map_mul]
      congr 1
      rw [mul_pow, ← pow_mul]
      have hexp : M * (d - i) + M * i = M * d := by
        rw [← mul_add, Nat.sub_add_cancel (le_of_lt hid)]
      calc
        tParamL⁻¹ ^ (M * (d - i)) * polyKToLGamma (P.coeff i) *
            (tParamL⁻¹ ^ (M * i) * (algebraMap O0Ring LGamma x) ^ i)
          = (tParamL⁻¹ ^ (M * (d - i)) * tParamL⁻¹ ^ (M * i)) *
              (polyKToLGamma (P.coeff i) * (algebraMap O0Ring LGamma x) ^ i) := by ring
        _ = tParamL⁻¹ ^ (M * d) * (polyKToLGamma (P.coeff i) * (algebraMap O0Ring LGamma x) ^ i) := by
          rw [← pow_add, hexp]
    rw [hterms, ← map_pow, ← map_add, mul_pow, ← pow_mul, ← mul_add, hP0, mul_zero, map_zero]
  exact ⟨M, ⟨lGammaEquivInf (tParamL⁻¹ ^ M * algebraMap O0Ring LGamma x), ⟨Q, hQmon, hQeval⟩⟩, rfl⟩

/-- Symmetrically, every `y ∈ OInfRing` becomes integral over `K[t]` after multiplying by a power of `t`. -/
theorem exists_pow_t_mul_mem_O0 (y : OInfRing) :
    ∃ (N : ℕ) (x : O0Ring),
      tParamL ^ N * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y) = algebraMap O0Ring LGamma x := by
  have hy_int : IsIntegral (Polynomial K) (algebraMap OInfRing LGammaInf y) := y.2
  obtain ⟨P, hPmon, hPy⟩ := hy_int
  let d := P.natDegree
  let M : ℕ := (Finset.range d).sup (fun i => (P.coeff i).natDegree) + 1
  have hshift : ∀ (i : ℕ), i < d → ∃ q : Polynomial K,
      polyKToLGamma q =
        tParamL ^ (M * (d - i)) * lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) := by
    intro i hi
    have hdeg_le : (P.coeff i).natDegree ≤ M * (d - i) := by
      have h1 : (P.coeff i).natDegree ≤ (Finset.range d).sup (fun j => (P.coeff j).natDegree) :=
        Finset.le_sup (f := fun j => (P.coeff j).natDegree) (Finset.mem_range.mpr hi)
      have hM : (P.coeff i).natDegree ≤ M := Nat.le_succ_of_le h1
      have h2 : 1 ≤ d - i := by omega
      calc
        (P.coeff i).natDegree ≤ M := hM
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * (d - i) := Nat.mul_le_mul_left M h2
    let f := P.coeff i
    let E := M * (d - i)
    refine ⟨∑ j ∈ Finset.range (f.natDegree + 1), Polynomial.monomial (E - j) (f.coeff j), ?_⟩
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow (P.coeff i)]
    simp only [map_sum, Polynomial.aeval_monomial, map_mul, map_pow, polyKInfToLGammaInf,
      polyKToLGamma, Polynomial.aeval_C, Polynomial.aeval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjE : j ≤ E := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hdeg_le
    have hpow : tParamL ^ E * tParamL⁻¹ ^ j = tParamL ^ (E - j) := by
      rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero j tParamL_ne_zero),
        ← pow_add, Nat.sub_add_cancel hjE]
    change algebraMap K LGamma (f.coeff j) * tParamL ^ (E - j) =
      tParamL ^ E * (algebraMap K LGamma (f.coeff j) * tParamL⁻¹ ^ j)
    rw [← hpow]; ring
  let qCoeff : ℕ → Polynomial K := fun i =>
    if h : i < d then Classical.choose (hshift i h) else 0
  let Q : Polynomial (Polynomial K) :=
    Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.monomial i (qCoeff i)
  have hQmon : Q.Monic := by
    have hlt : (∑ i ∈ Finset.range d, Polynomial.monomial i (qCoeff i)).degree < (Polynomial.X ^ d : Polynomial (Polynomial K)).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi =>
        lt_of_le_of_lt (Polynomial.degree_monomial_le i (qCoeff i)) (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    exact (Polynomial.monic_X_pow d).add_of_left hlt
  have hQeval : Polynomial.aeval (tParamL ^ M * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) Q = 0 := by
    have hP0 : (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ d +
        ∑ i ∈ Finset.range d, lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) *
          (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i = 0 := by
      have hsum := Polynomial.as_sum_range_C_mul_X_pow P
      have hev := congrArg (fun z => lGammaEquivInf.symm (Polynomial.aeval (algebraMap OInfRing LGammaInf y) z)) hsum
      have hPy' : Polynomial.aeval (algebraMap OInfRing LGammaInf y) P = 0 := hPy
      simp only [hPy', map_zero, Finset.sum_range_succ, hPmon.coeff_natDegree, map_add, map_sum,
        map_mul, map_one, one_mul, map_pow, Polynomial.aeval_X] at hev
      have hterms : ∑ i ∈ Finset.range d,
          lGammaEquivInf.symm (Polynomial.aeval (algebraMap OInfRing LGammaInf y) (Polynomial.C (P.coeff i))) *
            (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i =
          ∑ i ∈ Finset.range d, lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) *
            (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.aeval_C]; rfl
      rw [hterms, add_comm] at hev
      exact hev.symm
    simp only [Q, map_add, map_pow, map_sum, Polynomial.aeval_X, Polynomial.aeval_monomial]
    have hterms : ∑ i ∈ Finset.range d,
        algebraMap (Polynomial K) LGamma (qCoeff i) *
          (tParamL ^ M * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i =
        tParamL ^ (M * d) *
          ∑ i ∈ Finset.range d, lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) *
            (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i < d := Finset.mem_range.mp hi
      simp only [qCoeff, hid, ↓reduceDIte]
      have hspec : polyKToLGamma (Classical.choose (hshift i hid)) =
          tParamL ^ (M * (d - i)) * lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) :=
        Classical.choose_spec (hshift i hid)
      change polyKToLGamma (Classical.choose (hshift i hid)) * _ = _
      rw [hspec, mul_pow, ← pow_mul]
      have hexp : M * (d - i) + M * i = M * d := by
        rw [← mul_add, Nat.sub_add_cancel (le_of_lt hid)]
      calc
        tParamL ^ (M * (d - i)) * lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) *
            (tParamL ^ (M * i) * (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i)
          = (tParamL ^ (M * (d - i)) * tParamL ^ (M * i)) *
              (lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) *
                (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i) := by ring
        _ = tParamL ^ (M * d) * (lGammaEquivInf.symm (polyKInfToLGammaInf (P.coeff i)) *
              (lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y)) ^ i) := by
          rw [← pow_add, hexp]
    rw [hterms, mul_pow, ← pow_mul, ← mul_add, hP0, mul_zero]
  exact ⟨M, ⟨tParamL ^ M * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y), ⟨Q, hQmon, hQeval⟩⟩, rfl⟩

/-- Overlap rings `O0Ring[1/t]` and `OInfRing[1/t⁻¹]`. -/
abbrev O0AwayT := Localization.Away tO0
abbrev OInfAwayT := Localization.Away tOInf

/-- Embedding `O0AwayT ↪ LGamma`. -/
def o0AwayTToLGamma : O0AwayT →+* LGamma :=
  IsLocalization.Away.lift (S := O0AwayT) tO0 (g := algebraMap O0Ring LGamma)
    (by rw [algebraMap_tO0]; exact isUnit_iff_ne_zero.mpr tParamL_ne_zero)

theorem o0AwayTToLGamma_algebraMap (a : O0Ring) :
    o0AwayTToLGamma (algebraMap O0Ring O0AwayT a) = algebraMap O0Ring LGamma a :=
  IsLocalization.Away.lift_eq tO0 _ a

theorem o0AwayTToLGamma_injective : Function.Injective o0AwayTToLGamma := by
  intro x y hxy
  obtain ⟨⟨a1, ⟨_, k1, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tO0) x
  obtain ⟨⟨a2, ⟨_, k2, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tO0) y
  dsimp only at hxy ⊢
  let m1 : Submonoid.powers tO0 := ⟨tO0 ^ k1, ⟨k1, rfl⟩⟩
  let m2 : Submonoid.powers tO0 := ⟨tO0 ^ k2, ⟨k2, rfl⟩⟩
  have h1 := congrArg o0AwayTToLGamma (IsLocalization.mk'_spec' O0AwayT a1 m1)
  have h2 := congrArg o0AwayTToLGamma (IsLocalization.mk'_spec' O0AwayT a2 m2)
  simp only [map_mul, o0AwayTToLGamma_algebraMap] at h1 h2
  have hmul : algebraMap O0Ring LGamma (a1 * tO0 ^ k2) = algebraMap O0Ring LGamma (a2 * tO0 ^ k1) := by
    rw [map_mul, map_mul, ← h1, ← h2]
    change (algebraMap O0Ring LGamma (tO0 ^ k1) * o0AwayTToLGamma (IsLocalization.mk' O0AwayT a1 m1)) *
        algebraMap O0Ring LGamma (tO0 ^ k2) =
      (algebraMap O0Ring LGamma (tO0 ^ k2) * o0AwayTToLGamma (IsLocalization.mk' O0AwayT a2 m2)) *
        algebraMap O0Ring LGamma (tO0 ^ k1)
    rw [hxy]; ring
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap O0Ring O0AwayT) (by
    change tO0 ^ k2 * a1 = tO0 ^ k1 * a2
    rw [mul_comm, mul_comm (tO0 ^ k1), o0_algebraMap_injective hmul])

/-- Embedding `OInfAwayT ↪ LGammaInf`. -/
def oInfAwayTToLGammaInf : OInfAwayT →+* LGammaInf :=
  IsLocalization.Away.lift (S := OInfAwayT) tOInf (g := algebraMap OInfRing LGammaInf)
    (by rw [algebraMap_tOInf]; exact isUnit_iff_ne_zero.mpr (fun h0 =>
      inv_ne_zero tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm))))

theorem oInfAwayTToLGammaInf_algebraMap (b : OInfRing) :
    oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT b) = algebraMap OInfRing LGammaInf b :=
  IsLocalization.Away.lift_eq tOInf _ b

theorem oInfAwayTToLGammaInf_injective : Function.Injective oInfAwayTToLGammaInf := by
  intro x y hxy
  obtain ⟨⟨a1, ⟨_, k1, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tOInf) x
  obtain ⟨⟨a2, ⟨_, k2, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tOInf) y
  dsimp only at hxy ⊢
  let m1 : Submonoid.powers tOInf := ⟨tOInf ^ k1, ⟨k1, rfl⟩⟩
  let m2 : Submonoid.powers tOInf := ⟨tOInf ^ k2, ⟨k2, rfl⟩⟩
  have h1 := congrArg oInfAwayTToLGammaInf (IsLocalization.mk'_spec' OInfAwayT a1 m1)
  have h2 := congrArg oInfAwayTToLGammaInf (IsLocalization.mk'_spec' OInfAwayT a2 m2)
  simp only [map_mul, oInfAwayTToLGammaInf_algebraMap] at h1 h2
  have hmul : algebraMap OInfRing LGammaInf (a1 * tOInf ^ k2) = algebraMap OInfRing LGammaInf (a2 * tOInf ^ k1) := by
    rw [map_mul, map_mul, ← h1, ← h2]
    change (algebraMap OInfRing LGammaInf (tOInf ^ k1) * oInfAwayTToLGammaInf (IsLocalization.mk' OInfAwayT a1 m1)) *
        algebraMap OInfRing LGammaInf (tOInf ^ k2) =
      (algebraMap OInfRing LGammaInf (tOInf ^ k2) * oInfAwayTToLGammaInf (IsLocalization.mk' OInfAwayT a2 m2)) *
        algebraMap OInfRing LGammaInf (tOInf ^ k1)
    rw [hxy]; ring
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap OInfRing OInfAwayT) (by
    change tOInf ^ k2 * a1 = tOInf ^ k1 * a2
    rw [mul_comm, mul_comm (tOInf ^ k1), oInf_algebraMap_injective hmul])

private def o0ToOInfAwayTFun (x : O0Ring) : OInfAwayT :=
  let N := Classical.choose (exists_pow_tInv_mul_mem_OInf x)
  let y := Classical.choose (Classical.choose_spec (exists_pow_tInv_mul_mem_OInf x))
  IsLocalization.mk' OInfAwayT y (⟨tOInf ^ N, ⟨N, rfl⟩⟩ : Submonoid.powers tOInf)

private theorem oInfAwayTToLGammaInf_o0ToOInfAwayTFun (x : O0Ring) :
    oInfAwayTToLGammaInf (o0ToOInfAwayTFun x) = lGammaEquivInf (algebraMap O0Ring LGamma x) := by
  let N := Classical.choose (exists_pow_tInv_mul_mem_OInf x)
  let y := Classical.choose (Classical.choose_spec (exists_pow_tInv_mul_mem_OInf x))
  have hspec : lGammaEquivInf (tParamL⁻¹ ^ N * algebraMap O0Ring LGamma x) = algebraMap OInfRing LGammaInf y :=
    Classical.choose_spec (Classical.choose_spec (exists_pow_tInv_mul_mem_OInf x))
  let mN : Submonoid.powers tOInf := ⟨tOInf ^ N, ⟨N, rfl⟩⟩
  have hmk := congrArg oInfAwayTToLGammaInf (IsLocalization.mk'_spec' OInfAwayT y mN)
  rw [map_mul, oInfAwayTToLGammaInf_algebraMap, oInfAwayTToLGammaInf_algebraMap] at hmk
  change algebraMap OInfRing LGammaInf (tOInf ^ N) * oInfAwayTToLGammaInf (o0ToOInfAwayTFun x) =
      algebraMap OInfRing LGammaInf y at hmk
  rw [map_pow, algebraMap_tOInf] at hmk
  have hne : (lGammaEquivInf tParamL⁻¹) ^ N ≠ 0 :=
    pow_ne_zero N (fun h0 => inv_ne_zero tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm)))
  apply mul_left_cancel₀ hne
  rw [hmk, ← hspec, map_mul, map_pow]

/-- Overlap ring homomorphism `o0ToOInfAwayT : O0Ring →+* OInfRing[1/t⁻¹]`. -/
def o0ToOInfAwayT : O0Ring →+* OInfAwayT where
  toFun := o0ToOInfAwayTFun
  map_one' := oInfAwayTToLGammaInf_injective (by
    rw [oInfAwayTToLGammaInf_o0ToOInfAwayTFun, map_one, map_one, map_one])
  map_mul' x1 x2 := oInfAwayTToLGammaInf_injective (by
    rw [map_mul, oInfAwayTToLGammaInf_o0ToOInfAwayTFun, oInfAwayTToLGammaInf_o0ToOInfAwayTFun,
      oInfAwayTToLGammaInf_o0ToOInfAwayTFun, map_mul, map_mul])
  map_zero' := oInfAwayTToLGammaInf_injective (by
    rw [oInfAwayTToLGammaInf_o0ToOInfAwayTFun, map_zero, map_zero, map_zero])
  map_add' x1 x2 := oInfAwayTToLGammaInf_injective (by
    rw [map_add, oInfAwayTToLGammaInf_o0ToOInfAwayTFun, oInfAwayTToLGammaInf_o0ToOInfAwayTFun,
      oInfAwayTToLGammaInf_o0ToOInfAwayTFun, map_add, map_add])

theorem oInfAwayTToLGammaInf_o0ToOInfAwayT (x : O0Ring) :
    oInfAwayTToLGammaInf (o0ToOInfAwayT x) = lGammaEquivInf (algebraMap O0Ring LGamma x) :=
  oInfAwayTToLGammaInf_o0ToOInfAwayTFun x

theorem isUnit_o0ToOInfAwayT_tO0 : IsUnit (o0ToOInfAwayT tO0) := by
  have heq : o0ToOInfAwayT tO0 * algebraMap OInfRing OInfAwayT tOInf = 1 := by
    apply oInfAwayTToLGammaInf_injective
    rw [map_mul, map_one, oInfAwayTToLGammaInf_o0ToOInfAwayT, algebraMap_tO0,
      oInfAwayTToLGammaInf_algebraMap, algebraMap_tOInf, ← map_mul, mul_inv_cancel₀ tParamL_ne_zero,
      map_one]
  exact IsUnit.of_mul_eq_one _ heq

/-- Ring homomorphism `overlapHom : O0AwayT →+* OInfAwayT`. -/
def overlapHom : O0AwayT →+* OInfAwayT :=
  IsLocalization.Away.lift (S := O0AwayT) tO0 (g := o0ToOInfAwayT) isUnit_o0ToOInfAwayT_tO0

private theorem overlapHom_algebraMap (a : O0Ring) :
    overlapHom (algebraMap O0Ring O0AwayT a) = o0ToOInfAwayT a :=
  IsLocalization.Away.lift_eq tO0 _ a

theorem oInfAwayTToLGammaInf_overlapHom (z : O0AwayT) :
    oInfAwayTToLGammaInf (overlapHom z) = lGammaEquivInf (o0AwayTToLGamma z) := by
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tO0) z
  dsimp only
  let mk : Submonoid.powers tO0 := ⟨tO0 ^ k, ⟨k, rfl⟩⟩
  have hne : (lGammaEquivInf tParamL) ^ k ≠ 0 :=
    pow_ne_zero k (fun h0 => tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm)))
  apply mul_left_cancel₀ hne
  have hspec := IsLocalization.mk'_spec' O0AwayT a mk
  have h1 := congrArg (fun u => oInfAwayTToLGammaInf (overlapHom u)) hspec
  have h2 := congrArg (fun u => lGammaEquivInf (o0AwayTToLGamma u)) hspec
  simp only [map_mul, overlapHom_algebraMap, oInfAwayTToLGammaInf_o0ToOInfAwayT,
    o0AwayTToLGamma_algebraMap] at h1 h2
  have ht1 : lGammaEquivInf (algebraMap O0Ring LGamma mk.1) = (lGammaEquivInf tParamL) ^ k := by
    change lGammaEquivInf (algebraMap O0Ring LGamma (tO0 ^ k)) = _
    rw [map_pow, algebraMap_tO0, map_pow]
  rw [ht1] at h1 h2
  exact h1.trans h2.symm

theorem overlapHom_bijective : Function.Bijective overlapHom := by
  constructor
  · intro x y hxy
    apply o0AwayTToLGamma_injective
    apply lGammaEquivInf.injective
    rw [← oInfAwayTToLGammaInf_overlapHom, ← oInfAwayTToLGammaInf_overlapHom, hxy]
  · intro w
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers tOInf) w
    dsimp only
    let mkInf : Submonoid.powers tOInf := ⟨tOInf ^ k, ⟨k, rfl⟩⟩
    obtain ⟨N, a, hNa⟩ := exists_pow_t_mul_mem_O0 b
    let mN : Submonoid.powers tO0 := ⟨tO0 ^ N, ⟨N, rfl⟩⟩
    refine ⟨IsLocalization.mk' O0AwayT (a * tO0 ^ k) mN, ?_⟩
    apply oInfAwayTToLGammaInf_injective
    rw [oInfAwayTToLGammaInf_overlapHom]
    have h1 := congrArg o0AwayTToLGamma (IsLocalization.mk'_spec' O0AwayT (a * tO0 ^ k) mN)
    rw [map_mul, o0AwayTToLGamma_algebraMap, o0AwayTToLGamma_algebraMap] at h1
    change algebraMap O0Ring LGamma (tO0 ^ N) * o0AwayTToLGamma (IsLocalization.mk' O0AwayT (a * tO0 ^ k) mN) =
        algebraMap O0Ring LGamma (a * tO0 ^ k) at h1
    simp only [map_mul, map_pow, algebraMap_tO0] at h1
    have h2 := congrArg oInfAwayTToLGammaInf (IsLocalization.mk'_spec' OInfAwayT b mkInf)
    rw [map_mul, oInfAwayTToLGammaInf_algebraMap, oInfAwayTToLGammaInf_algebraMap] at h2
    change algebraMap OInfRing LGammaInf (tOInf ^ k) * oInfAwayTToLGammaInf (IsLocalization.mk' OInfAwayT b mkInf) =
        algebraMap OInfRing LGammaInf b at h2
    rw [map_pow, algebraMap_tOInf] at h2
    have hne : (lGammaEquivInf tParamL) ^ N * (lGammaEquivInf tParamL⁻¹) ^ k ≠ 0 :=
      mul_ne_zero
        (pow_ne_zero N (fun h0 => tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm))))
        (pow_ne_zero k (fun h0 => inv_ne_zero tParamL_ne_zero (lGammaEquivInf.injective (h0.trans (map_zero _).symm))))
    apply mul_left_cancel₀ hne
    have hL : (lGammaEquivInf tParamL) ^ N * (lGammaEquivInf tParamL⁻¹) ^ k *
        lGammaEquivInf (o0AwayTToLGamma (IsLocalization.mk' O0AwayT (a * tO0 ^ k) mN)) =
        lGammaEquivInf (tParamL ^ N * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf b)) := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
      congr 1
      have hmul : tParamL ^ N * tParamL⁻¹ ^ k *
          o0AwayTToLGamma (IsLocalization.mk' O0AwayT (a * tO0 ^ k) mN) =
          tParamL⁻¹ ^ k * (tParamL ^ N * o0AwayTToLGamma (IsLocalization.mk' O0AwayT (a * tO0 ^ k) mN)) := by ring
      rw [hmul, h1, ← hNa]
      have hinvk : tParamL⁻¹ ^ k * tParamL ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ tParamL_ne_zero, one_pow]
      calc
        tParamL⁻¹ ^ k * (tParamL ^ N * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf b) * tParamL ^ k)
          = (tParamL⁻¹ ^ k * tParamL ^ k) * (tParamL ^ N * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf b)) := by ring
        _ = tParamL ^ N * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf b) := by rw [hinvk, one_mul]
    have hR : (lGammaEquivInf tParamL) ^ N * (lGammaEquivInf tParamL⁻¹) ^ k *
        oInfAwayTToLGammaInf (IsLocalization.mk' OInfAwayT b mkInf) =
        lGammaEquivInf (tParamL ^ N * lGammaEquivInf.symm (algebraMap OInfRing LGammaInf b)) := by
      rw [mul_assoc, h2, map_mul, map_pow, lGammaEquivInf.apply_symm_apply]
    exact hL.trans hR.symm

/-- Ring equivalence `overlapEquiv : O0Ring[1/t] ≃+* OInfRing[1/t⁻¹]`. -/
def overlapEquiv : O0AwayT ≃+* OInfAwayT := RingEquiv.ofBijective overlapHom overlapHom_bijective

/-- Glue two schemes `U₀, U₁` along open immersions `f₀ : V₀ ⟶ U₀`,
`f₁ : V₁ ⟶ U₁` identified by an isomorphism `e : V₀ ≅ V₁`. -/
abbrev glueTwo {U₀ U₁ V₀ V₁ : Scheme.{0}}
    (f₀ : V₀ ⟶ U₀) (f₁ : V₁ ⟶ U₁) [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    (e : V₀ ≅ V₁) : Scheme.GlueData.{0} where
  J := Bool
  U b := if b then U₁ else U₀
  V ij := match ij.1, ij.2 with
    | false, false => U₀
    | true, true => U₁
    | false, true => V₀
    | true, false => V₁
  f i j := match i, j with
    | false, false => 𝟙 U₀
    | true, true => 𝟙 U₁
    | false, true => f₀
    | true, false => f₁
  f_mono i j := match i, j with
    | false, false => inferInstance
    | true, true => inferInstance
    | false, true => inferInstance
    | true, false => inferInstance
  f_open i j := match i, j with
    | false, false => inferInstance
    | true, true => inferInstance
    | false, true => inferInstance
    | true, false => inferInstance
  f_id i := match i with
    | false => inferInstance
    | true => inferInstance
  t i j := match i, j with
    | false, false => 𝟙 U₀
    | true, true => 𝟙 U₁
    | false, true => e.hom
    | true, false => e.inv
  t_id i := match i with
    | false => rfl
    | true => rfl
  t' i j k := match i, j, k with
    | false, false, false => 𝟙 _
    | true, true, true => 𝟙 _
    | false, false, true => (pullbackSymmetry (𝟙 U₀) f₀).hom
    | true, true, false => (pullbackSymmetry (𝟙 U₁) f₁).hom
    | false, true, false => pullback.lift (pullback.fst f₀ (𝟙 U₀) ≫ e.hom) (pullback.fst f₀ (𝟙 U₀) ≫ e.hom) rfl
    | true, false, true => pullback.lift (pullback.fst f₁ (𝟙 U₁) ≫ e.inv) (pullback.fst f₁ (𝟙 U₁) ≫ e.inv) rfl
    | false, true, true => pullback.lift (pullback.fst f₀ f₀ ≫ e.hom ≫ f₁) (pullback.fst f₀ f₀ ≫ e.hom) (by simp)
    | true, false, false => pullback.lift (pullback.fst f₁ f₁ ≫ e.inv ≫ f₀) (pullback.fst f₁ f₁ ≫ e.inv) (by simp)
  t_fac i j k := by
    cases i <;> cases j <;> cases k
    · simp only [Category.id_comp, Category.comp_id]
      exact (cancel_mono (𝟙 U₀)).mp pullback.condition.symm
    · simp
    · simp [pullback.lift_snd]
    · simp [pullback.lift_snd]
    · simp [pullback.lift_snd]
    · simp [pullback.lift_snd]
    · simp
    · simp only [Category.id_comp, Category.comp_id]
      exact (cancel_mono (𝟙 U₁)).mp pullback.condition.symm
  cocycle i j k := by
    cases i <;> cases j <;> cases k
    · simp
    · apply pullback.hom_ext <;>
        simp [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
      have hmono : pullback.fst (𝟙 U₀) f₀ = pullback.snd (𝟙 U₀) f₀ ≫ f₀ := by
        simpa using pullback.condition (f := 𝟙 U₀) (g := f₀)
      rw [hmono]
    · apply pullback.hom_ext <;>
        simp [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
      have hmono : pullback.snd f₀ (𝟙 U₀) = pullback.fst f₀ (𝟙 U₀) ≫ f₀ := by
        simpa using (pullback.condition (f := f₀) (g := 𝟙 U₀)).symm
      rw [hmono]
    · apply pullback.hom_ext
      · simp [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc]
      · simp only [Category.assoc, pullback.lift_snd, pullbackSymmetry_hom_comp_fst_assoc]
        rw [pullback.lift_snd_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
        exact (cancel_mono f₀).mp (pullback.condition (f := f₀) (g := f₀))
    · apply pullback.hom_ext
      · simp [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc]
      · simp only [Category.assoc, pullback.lift_snd, pullbackSymmetry_hom_comp_fst_assoc]
        rw [pullback.lift_snd_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        exact (cancel_mono f₁).mp (pullback.condition (f := f₁) (g := f₁))
    · apply pullback.hom_ext <;>
        simp [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
      have hmono : pullback.snd f₁ (𝟙 U₁) = pullback.fst f₁ (𝟙 U₁) ≫ f₁ := by
        simpa using (pullback.condition (f := f₁) (g := 𝟙 U₁)).symm
      rw [hmono]
    · apply pullback.hom_ext <;>
        simp [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
      have hmono : pullback.fst (𝟙 U₁) f₁ = pullback.snd (𝟙 U₁) f₁ ≫ f₁ := by
        simpa using pullback.condition (f := 𝟙 U₁) (g := f₁)
      rw [hmono]
    · simp

/-- Glue data for the smooth proper curve `C = Spec O0Ring ∪_{Spec O0Ring[1/t]} Spec OInfRing`. -/
abbrev curveGlueData : Scheme.GlueData.{0} :=
  glueTwo
    (Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT)))
    (Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)))
    (Scheme.Spec.mapIso overlapEquiv.symm.toCommRingCatIso.op)

/-- The smooth proper curve `C` over `Spec K` normalizing the generic norm-contact fiber `Γ_K`. -/
abbrev curveC : Scheme.{0} := curveGlueData.glued

instance (b : Bool) : IsOpenImmersion (curveGlueData.ι b) := curveGlueData.ι_isOpenImmersion b

/-- Explicit 2-chart open cover `{V_0, V_∞}` of `curveC` indexed by `Bool`. -/
@[simps! I₀ X f]
def curveOpenCover : curveC.OpenCover where
  I₀ := Bool
  X b := if b then Spec (CommRingCat.of OInfRing) else Spec (CommRingCat.of O0Ring)
  f b := curveGlueData.ι b
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun b => curveGlueData.ι_isOpenImmersion b⟩
    obtain ⟨b, y, hy⟩ := curveGlueData.ι_jointly_surjective x
    exact ⟨b, y, hy⟩

private def sCChart (b : Bool) :
    (if b then Spec (CommRingCat.of OInfRing) else Spec (CommRingCat.of O0Ring)) ⟶ SpecK :=
  match b with
  | false => Spec.map (CommRingCat.ofHom (algebraMap K O0Ring))
  | true => Spec.map (CommRingCat.ofHom (algebraMap K OInfRing))

private theorem sC_glue_compat (i j : Bool) :
    pullback.fst (curveGlueData.ι i) (curveGlueData.ι j) ≫ sCChart i =
      pullback.snd (curveGlueData.ι i) (curveGlueData.ι j) ≫ sCChart j := by
  let iso := Limits.IsLimit.conePointUniqueUpToIso (Limits.limit.isLimit _) (curveGlueData.vPullbackConeIsLimit i j)
  rw [← cancel_epi iso.inv]
  have hfst : iso.inv ≫ pullback.fst _ _ = curveGlueData.f i j :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingCospan.left
  have hsnd : iso.inv ≫ pullback.snd _ _ = curveGlueData.t i j ≫ curveGlueData.f j i :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingCospan.right
  rw [reassoc_of% hfst, reassoc_of% hsnd]
  cases i <;> cases j
  · rfl
  · change Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K O0Ring)) =
      Spec.map (CommRingCat.ofHom overlapEquiv.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K OInfRing))
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    apply overlapEquiv.injective
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    have hinv : overlapEquiv (overlapEquiv.symm.toRingHom
        (algebraMap OInfRing OInfAwayT (algebraMap K OInfRing c))) =
        algebraMap OInfRing OInfAwayT (algebraMap K OInfRing c) :=
      overlapEquiv.apply_symm_apply _
    rw [hinv]
    apply oInfAwayTToLGammaInf_injective
    change oInfAwayTToLGammaInf (overlapHom (algebraMap O0Ring O0AwayT (algebraMap K O0Ring c))) =
      oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT (algebraMap K OInfRing c))
    rw [oInfAwayTToLGammaInf_overlapHom, o0AwayTToLGamma_algebraMap,
      oInfAwayTToLGammaInf_algebraMap,
      ← IsScalarTower.algebraMap_apply K O0Ring LGamma,
      ← IsScalarTower.algebraMap_apply K OInfRing LGammaInf]
    rfl
  · change Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K OInfRing)) =
      Spec.map (CommRingCat.ofHom overlapEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O0Ring O0AwayT)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K O0Ring))
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    apply oInfAwayTToLGammaInf_injective
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
    change oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT (algebraMap K OInfRing c)) =
      oInfAwayTToLGammaInf (overlapHom (algebraMap O0Ring O0AwayT (algebraMap K O0Ring c)))
    rw [oInfAwayTToLGammaInf_overlapHom, o0AwayTToLGamma_algebraMap,
      oInfAwayTToLGammaInf_algebraMap,
      ← IsScalarTower.algebraMap_apply K O0Ring LGamma,
      ← IsScalarTower.algebraMap_apply K OInfRing LGammaInf]
    rfl
  · rfl

/-- Structure morphism `sC : curveC ⟶ Spec K`. -/
def sC : curveC ⟶ SpecK :=
  curveOpenCover.glueMorphisms sCChart sC_glue_compat

/-- The 2-open affine cover `{V_0, V_∞}` of `curveC`. -/
def curveOpen (b : Bool) : curveC.Opens := (curveGlueData.ι b).opensRange

theorem isAffineOpen_curveOpen (b : Bool) : IsAffineOpen (curveOpen b) := by
  cases b
  · have : IsAffine (curveGlueData.U false) := inferInstanceAs (IsAffine (Spec (CommRingCat.of O0Ring)))
    exact AlgebraicGeometry.isAffineOpen_opensRange (curveGlueData.ι false)
  · have : IsAffine (curveGlueData.U true) := inferInstanceAs (IsAffine (Spec (CommRingCat.of OInfRing)))
    exact AlgebraicGeometry.isAffineOpen_opensRange (curveGlueData.ι true)

theorem iSup_curveOpen_eq_top : ⨆ b : Bool, curveOpen b = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  obtain ⟨b, y, rfl⟩ := curveGlueData.ι_jointly_surjective x
  exact ⟨b, Set.mem_range_self y⟩

/-- Smooth affine open `U₁ = Spec R₁ ↪ V₀ ↪ curveC`. -/
def curveU1Hom : Spec (CommRingCat.of R1) ⟶ curveC :=
  Spec.map (CommRingCat.ofHom (algebraMap O0Ring R1)) ≫ curveGlueData.ι false

instance : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O0Ring R1))) :=
  AlgebraicGeometry.IsOpenImmersion.of_isLocalization sOpen

instance : IsOpenImmersion curveU1Hom :=
  @AlgebraicGeometry.IsOpenImmersion.comp _ _ _ _ _ inferInstance (curveGlueData.ι_isOpenImmersion false)

def curveU1 : curveC.Opens := curveU1Hom.opensRange

theorem isAffineOpen_curveU1 : IsAffineOpen curveU1 :=
  AlgebraicGeometry.isAffineOpen_opensRange curveU1Hom

theorem curveU1_le_curveOpen_false : curveU1 ≤ curveOpen false := by
  rintro x ⟨y, rfl⟩
  change _ ∈ Set.range _
  exact ⟨Spec.map (CommRingCat.ofHom (algebraMap O0Ring R1)) y, rfl⟩

/-- `K`-algebra equivalence `overlapAlgEquiv : O0AwayT ≃ₐ[K] OInfAwayT`. -/
def overlapAlgEquiv : O0AwayT ≃ₐ[K] OInfAwayT where
  __ := overlapEquiv
  commutes' c := by
    apply oInfAwayTToLGammaInf_injective
    change oInfAwayTToLGammaInf (overlapHom (algebraMap O0Ring O0AwayT (algebraMap K O0Ring c))) =
      oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT (algebraMap K OInfRing c))
    rw [oInfAwayTToLGammaInf_overlapHom, o0AwayTToLGamma_algebraMap, oInfAwayTToLGammaInf_algebraMap,
      ← IsScalarTower.algebraMap_apply K O0Ring LGamma,
      ← IsScalarTower.algebraMap_apply K OInfRing LGammaInf]
    rfl

/-- Bundled separatedness of `C / Spec K`, algebraicity of global functions on `C`, and `R₁`-clearing of `F_Z`. -/
structure CurveFinalBundle : Prop where
  isSeparated_sC : IsSeparated sC
  globalFunc_isAlgebraic_over_K : ∀ (x : O0Ring) (y : OInfRing),
    lGammaEquivInf (algebraMap O0Ring LGamma x) = algebraMap OInfRing LGammaInf y →
    IsAlgebraic K (algebraMap O0Ring LGamma x)
  exists_r_FZ_mem_ideal_R1 :
    ∃ (r : R1) (A B : MvPolynomial (Fin 4) R1),
      r ≠ 0 ∧
      MvPolynomial.C r * MvPolynomial.map (algebraMap K R1) F_Z = A * Q2_R1 + B * h_R1

end CurveOverK

end FptNormContactMap


