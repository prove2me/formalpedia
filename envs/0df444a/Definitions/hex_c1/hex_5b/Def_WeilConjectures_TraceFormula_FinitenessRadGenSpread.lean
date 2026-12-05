-- Prove2me | Definitions.hex_c1.hex_5b.Def_WeilConjectures_TraceFormula_FinitenessRadGenSpread
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenSpread
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:54.699965+00:00
-- url     : https://prove2.me/theorems/c15bef6b-f882-59ff-803a-c31b7a08195d
-- title:
--   Spreading out from the fraction field
-- statement:
--   For a field $L$, an $L[X]$-algebra $C$ and an extension $E/L$, `BC L C E` $=E\otimes_LC$, an $E[X]$-algebra through $X\mapsto1\otimes X$.
--   - `polyBCEquiv`: $E[X]\otimes_{L[X]}C\cong$ `BC L C E` (with `polyBCHom`, `polyBCInv`).
--   - `CL B0 C0` $=\operatorname{Frac}(B_0)[X]\otimes_{B_0[X]}C_0$ with its algebra structures, `clInr`, `gL`.
--   - `frobB`, `algFrobFrac`, `algB0L'`: Frobenius twists of $B_0$ and of its fraction field; `TT`, `genEquiv0`, `genEquiv`, `genIntEquiv`: identifications of the generic fibre of the twisted chart algebra with a base change of `CL`, and of their integral closures.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessRadGenChart

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Spreading out from the fraction field -/

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

section PolyBC

attribute [local instance] Polynomial.algebra

variable (L : Type) [Field L] (C : Type) [CommRing C] [Algebra L C] [Algebra L[X] C]
  [IsScalarTower L L[X] C] (E : Type) [Field E] [Algebra L E]

/-- `BC L C E` as an `L[X]`-algebra. -/
abbrev algLXBC : Algebra L[X] (BC L C E) :=
  ((algebraMap E[X] (BC L C E)).comp (algebraMap L[X] E[X])).toAlgebra

attribute [local instance] algLXBC

/-- Scalar tower `L[X] → E[X] → BC L C E`. Registered as an instance. -/
instance instIsScalarTowerPolynomialBC_1 : IsScalarTower L[X] E[X] (BC L C E) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The map `E[X] ⊗[L[X]] C → BC L C E`. -/
def polyBCHom : E[X] ⊗[L[X]] C →ₐ[E[X]] BC L C E :=
  Algebra.TensorProduct.lift (Algebra.ofId E[X] (BC L C E))
    { (bcInr L C E).toRingHom with
      commutes' := fun p ↦ (algebraMap_map_bc L C E p).symm }
    fun _ _ ↦ Commute.all _ _

lemma polyBCHom_tmul (p : E[X]) (c : C) :
    polyBCHom L C E (p ⊗ₜ c) = algebraMap E[X] (BC L C E) p * bcInr L C E c := rfl

/-- The inverse map `BC L C E → E[X] ⊗[L[X]] C`. -/
def polyBCInv : BC L C E →ₐ[L] E[X] ⊗[L[X]] C :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft (S := L) (R := L[X])).comp
      (IsScalarTower.toAlgHom L E E[X]))
    ((Algebra.TensorProduct.includeRight : C →ₐ[L[X]] E[X] ⊗[L[X]] C).restrictScalars L)
    fun _ _ ↦ Commute.all _ _

lemma polyBCInv_tmul (e : E) (c : C) :
    polyBCInv L C E (by exact e ⊗ₜ c) = (Polynomial.C e ⊗ₜ (1 : C)) * ((1 : E[X]) ⊗ₜ c) := rfl

lemma polyBCInv_bcX : polyBCInv L C E (bcX L C E) = (Polynomial.X : E[X]) ⊗ₜ[L[X]] (1 : C) := by
  change polyBCInv L C E (by exact (1 : E) ⊗ₜ algebraMap L[X] C X) = _
  rw [polyBCInv_tmul, map_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul,
    Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
    Polynomial.algebraMap_def, Polynomial.coe_mapRingHom, Polynomial.map_X]

lemma polyBCInv_algebraMap (p : E[X]) :
    polyBCInv L C E (algebraMap E[X] (BC L C E) p) = p ⊗ₜ[L[X]] (1 : C) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, TensorProduct.add_tmul]
  | monomial n e =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
    change polyBCInv L C E (Polynomial.aeval (bcX L C E) (Polynomial.C e)) *
      polyBCInv L C E (Polynomial.aeval (bcX L C E) Polynomial.X) ^ n = _
    rw [Polynomial.aeval_C, Polynomial.aeval_X, polyBCInv_bcX]
    change polyBCInv L C E (by exact e ⊗ₜ (1 : C)) * _ = _
    rw [polyBCInv_tmul, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_pow, mul_one, mul_one, mul_one]

/-- `E[X] ⊗[L[X]] C ≃ BC L C E`. -/
def polyBCEquiv : E[X] ⊗[L[X]] C ≃ₐ[E[X]] BC L C E :=
  AlgEquiv.ofBijective (polyBCHom L C E) <| by
    refine Function.bijective_iff_has_inverse.mpr ⟨polyBCInv L C E, fun z ↦ ?_, fun w ↦ ?_⟩
    · induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul p c =>
        rw [polyBCHom_tmul, map_mul, polyBCInv_algebraMap]
        change _ * polyBCInv L C E (by exact (1 : E) ⊗ₜ c) = _
        rw [polyBCInv_tmul, map_one, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, mul_one, one_mul]
    · change polyBCHom L C E (polyBCInv L C E w) = w
      induction w using TensorProduct.induction_on with
      | zero => exact (congrArg _ (map_zero (polyBCInv L C E))).trans (map_zero _)
      | add x y hx hy =>
        exact (congrArg _ (map_add (polyBCInv L C E) x y)).trans
          ((map_add _ _ _).trans (congrArg₂ (· + ·) hx hy))
      | tmul e c =>
        rw [polyBCInv_tmul, map_mul, polyBCHom_tmul, polyBCHom_tmul, map_one, map_one, mul_one,
          one_mul, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
        change ((e ⊗ₜ[L] (1 : C)) * ((1 : E) ⊗ₜ[L] c) : E ⊗[L] C) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end PolyBC

section CL

attribute [local instance] Polynomial.algebra

variable (B0 : Type) [CommRing B0] [IsDomain B0] (C0 : Type) [CommRing C0] [IsDomain C0]
  [Algebra B0[X] C0] [Algebra.Etale B0[X] C0]

local notation "LL" => FractionRing B0

/-- The generic fibre `Frac(B₀)[X] ⊗[B₀[X]] C₀`. -/
def CL : Type := (FractionRing B0)[X] ⊗[B0[X]] C0

/-- `CL B0 C0` is a commutative ring. Registered as an instance. -/
instance instCommRingCL : CommRing (CL B0 C0) := Algebra.TensorProduct.instCommRing

/-- `CL` is a `Frac(B₀)[X]`-algebra. Registered as an instance. -/
instance instAlgebraPolynomialFractionRingCL : Algebra (FractionRing B0)[X] (CL B0 C0) :=
  inferInstanceAs (Algebra (FractionRing B0)[X] ((FractionRing B0)[X] ⊗[B0[X]] C0))

/-- `CL` is a `Frac(B₀)`-algebra. Registered as an instance. -/
instance instAlgebraFractionRingCL : Algebra (FractionRing B0) (CL B0 C0) :=
  inferInstanceAs (Algebra (FractionRing B0) ((FractionRing B0)[X] ⊗[B0[X]] C0))

/-- `CL` is a `B₀[X]`-algebra. Registered as an instance. -/
instance instAlgebraPolynomialCL : Algebra B0[X] (CL B0 C0) :=
  inferInstanceAs (Algebra B0[X] ((FractionRing B0)[X] ⊗[B0[X]] C0))

/-- Scalar tower `Frac(B₀) → Frac(B₀)[X] → CL`. Registered as an instance. -/
instance instIsScalarTowerFractionRingPolynomialCL : IsScalarTower (FractionRing B0) (FractionRing B0)[X] (CL B0 C0) :=
  inferInstanceAs (IsScalarTower (FractionRing B0) (FractionRing B0)[X]
    ((FractionRing B0)[X] ⊗[B0[X]] C0))

/-- Scalar tower `B₀[X] → Frac(B₀)[X] → CL`. Registered as an instance. -/
instance instIsScalarTowerPolynomialFractionRingCL : IsScalarTower B0[X] (FractionRing B0)[X] (CL B0 C0) :=
  inferInstanceAs (IsScalarTower B0[X] (FractionRing B0)[X] ((FractionRing B0)[X] ⊗[B0[X]] C0))

/-- The inclusion `C₀ → CL B0 C0`. -/
def clInr : C0 →ₐ[B0[X]] CL B0 C0 := Algebra.TensorProduct.includeRight

omit [IsDomain B0] [IsDomain C0] [Algebra.Etale B0[X] C0] in
lemma clInr_apply (c : C0) : clInr B0 C0 c = (by exact (1 : LL[X]) ⊗ₜ[B0[X]] c : CL B0 C0) := rfl

theorem smooth_CL : Algebra.Smooth LL (CL B0 C0) := by
  have : Algebra.Etale LL[X] (CL B0 C0) :=
    inferInstanceAs (Algebra.Etale LL[X] ((FractionRing B0)[X] ⊗[B0[X]] C0))
  have : Algebra.Smooth LL LL[X] := {}
  exact Algebra.Smooth.comp LL LL[X] (CL B0 C0)

variable (g0 : B0[X]) (hu : IsUnit (algebraMap B0[X] C0 g0))
  (hi : ∀ c : C0, ∃ n : ℕ, IsIntegral B0[X] (algebraMap B0[X] C0 g0 ^ n * c))

/-- The image of `g₀` in `Frac(B₀)[X]`. -/
abbrev gL : LL[X] := g0.map (algebraMap B0 LL)

omit [IsDomain B0] [IsDomain C0] [Algebra.Etale B0[X] C0] in
lemma algebraMap_CL_comm (p : B0[X]) : algebraMap LL[X] (CL B0 C0) (algebraMap B0[X] LL[X] p) =
    clInr B0 C0 (algebraMap B0[X] C0 p) := by
  rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]

omit [IsDomain B0] [IsDomain C0] [Algebra.Etale B0[X] C0] in
lemma algebraMap_gL : algebraMap LL[X] (CL B0 C0) (gL B0 g0) =
    clInr B0 C0 (algebraMap B0[X] C0 g0) :=
  algebraMap_CL_comm B0 C0 g0

include hu in
theorem isUnit_gL : IsUnit (algebraMap LL[X] (CL B0 C0) (gL B0 g0)) := by
  rw [algebraMap_gL]
  exact hu.map (clInr B0 C0)

end CL

section Gen

attribute [local instance] Polynomial.algebra

variable (B0 : Type) [CommRing B0] [IsDomain B0] (e : ℕ)

/-- The Frobenius twist of `B₀`. -/
abbrev frobB : Algebra B0 (FrobTw B0 e) := (iterateFrobenius B0 (ringExpChar B0) e).toAlgebra

/-- The fraction field of the Frobenius twist as an algebra over the fraction field of `B₀`. -/
instance algFrobFrac : Algebra (FrobTw B0 e) (FrobTw (FractionRing B0) e) :=
  inferInstanceAs (Algebra B0 (FractionRing B0))

/-- Fraction field of the Frobenius twist. Registered as an instance. -/
instance instIsFractionRingFrobTwFractionRing : IsFractionRing (FrobTw B0 e) (FrobTw (FractionRing B0) e) :=
  inferInstanceAs (IsFractionRing B0 (FractionRing B0))

/-- The Frobenius twist of the fraction field is a domain. Registered as an instance. -/
instance instIsDomainFrobTwFractionRing : IsDomain (FrobTw (FractionRing B0) e) := inferInstanceAs (IsDomain (FractionRing B0))

attribute [local instance] frobB

/-- The algebra structure from `B₀` to the twisted fraction field. -/
abbrev algB0L' : Algebra B0 (FrobTw (FractionRing B0) e) :=
  ((algebraMap (FrobTw B0 e) (FrobTw (FractionRing B0) e)).comp
    (algebraMap B0 (FrobTw B0 e))).toAlgebra

attribute [local instance] algB0L'

/-- Scalar tower for the twisted fraction field. Registered as an instance. -/
instance instIsScalarTowerFrobTwFractionRing : IsScalarTower B0 (FrobTw B0 e) (FrobTw (FractionRing B0) e) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

attribute [local instance] frobAlgebra in
theorem isScalarTower_frob :
    IsScalarTower B0 (FractionRing B0) (FrobTw (FractionRing B0) e) := by
  refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
  have hq : ringExpChar (FractionRing B0) = ringExpChar B0 :=
    ringExpChar_eq_of_injective (algebraMap B0 (FractionRing B0))
      (IsFractionRing.injective B0 (FractionRing B0))
  change algebraMap B0 (FractionRing B0) (x ^ ringExpChar B0 ^ e) =
    (algebraMap B0 (FractionRing B0) x) ^ ringExpChar (FractionRing B0) ^ e
  rw [hq, map_pow]

end Gen

section GenEquiv

attribute [local instance] Polynomial.algebra frobB algB0L' frobAlgebra isScalarTower_frob

variable (B0 : Type) [CommRing B0] [IsDomain B0] (e : ℕ) (C0 : Type) [CommRing C0]
  [Algebra B0[X] C0]

/-- The twisted chart algebra over the Frobenius twist of `B₀`. -/
abbrev TT : Type := (FrobTw B0 e)[X] ⊗[B0[X]] C0

/-- First identification of the generic fibre of `TT` with a base change of `CL`. -/
def genEquiv0 : (FrobTw (FractionRing B0) e)[X] ⊗[B0[X]] C0 ≃ₐ[(FrobTw (FractionRing B0) e)[X]]
    (FrobTw (FractionRing B0) e)[X] ⊗[(FractionRing B0)[X]] CL B0 C0 :=
  (Algebra.TensorProduct.cancelBaseChange B0[X] (FractionRing B0)[X]
    (FrobTw (FractionRing B0) e)[X] (FrobTw (FractionRing B0) e)[X] C0).symm

/-- The generic fibre of `TT` as a base change of `CL`. -/
def genEquiv : (FrobTw (FractionRing B0) e)[X] ⊗[(FrobTw B0 e)[X]] TT B0 e C0 ≃ₐ[(FrobTw (FractionRing B0) e)[X]]
    BC (FractionRing B0) (CL B0 C0) (FrobTw (FractionRing B0) e) :=
  ((Algebra.TensorProduct.cancelBaseChange B0[X] (FrobTw B0 e)[X]
    (FrobTw (FractionRing B0) e)[X] (FrobTw (FractionRing B0) e)[X] C0).trans
    (genEquiv0 B0 e C0)).trans (polyBCEquiv (FractionRing B0) (CL B0 C0) (FrobTw (FractionRing B0) e))

/-- The corresponding identification of integral closures. -/
def genIntEquiv : (FrobTw (FractionRing B0) e)[X] ⊗[(FrobTw B0 e)[X]]
      integralClosure (FrobTw B0 e)[X] (TT B0 e C0) ≃ₐ[(FrobTw (FractionRing B0) e)[X]]
    integralClosure (FrobTw (FractionRing B0) e)[X]
      (BC (FractionRing B0) (CL B0 C0) (FrobTw (FractionRing B0) e)) :=
  have : IsLocalization ((nonZeroDivisors (FrobTw B0 e)).map Polynomial.C)
      (FrobTw (FractionRing B0) e)[X] := Polynomial.isLocalization _ _
  (AlgEquiv.ofBijective (TensorProduct.toIntegralClosure (FrobTw B0 e)[X]
    (FrobTw (FractionRing B0) e)[X] (TT B0 e C0))
    (TensorProduct.toIntegralClosure_bijective_of_isLocalization
      ((nonZeroDivisors (FrobTw B0 e)).map Polynomial.C))).trans
    (genEquiv B0 e C0).mapIntegralClosure

theorem smooth_gen (h : Algebra.Smooth (FrobTw (FractionRing B0) e)
      (integralClosure (FrobTw (FractionRing B0) e)[X]
        (BC (FractionRing B0) (CL B0 C0) (FrobTw (FractionRing B0) e)))) :
    Algebra.Smooth (FrobTw (FractionRing B0) e) ((FrobTw (FractionRing B0) e)[X] ⊗[(FrobTw B0 e)[X]]
      integralClosure (FrobTw B0 e)[X] (TT B0 e C0)) :=
  Algebra.Smooth.of_equiv ((genIntEquiv B0 e C0).symm.restrictScalars (FrobTw (FractionRing B0) e))

end GenEquiv

section SmoothAt

theorem isSmoothAt_of_formallySmooth_localization {R' K' N S : Type} [CommRing R'] [IsDomain R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K'] [CommRing N] [Algebra R' N] [CommRing S]
    [Algebra N S] [Algebra K' S] [Algebra R' S] [IsScalarTower R' N S] [IsScalarTower R' K' S]
    (M : Submonoid N) [IsLocalization M S] [Algebra.FormallySmooth K' S] (y : Ideal N)
    [y.IsPrime] (hy : Disjoint (M : Set N) y) : Algebra.IsSmoothAt R' y := by
  have hp : (y.map (algebraMap N S)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S y
    ‹_› hy
  have hc : (y.map (algebraMap N S)).comap (algebraMap N S) = y :=
    IsLocalization.comap_map_of_isPrime_disjoint (I := y) M S ‹_› hy
  let T := Localization.AtPrime (y.map (algebraMap N S))
  have : Algebra.FormallySmooth S T :=
    Algebra.FormallySmooth.of_isLocalization (y.map (algebraMap N S)).primeCompl
  have : Algebra.FormallySmooth K' T := Algebra.FormallySmooth.comp K' S T
  have : Algebra.FormallySmooth R' K' :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors R')
  have : IsScalarTower R' K' T := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R' S T, IsScalarTower.algebraMap_apply R' K' S,
      ← IsScalarTower.algebraMap_apply K' S T]
  have : Algebra.FormallySmooth R' T := Algebra.FormallySmooth.comp R' K' T
  have hT : IsLocalization.AtPrime T y := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M T
      (y.map (algebraMap N S))
    have hsub : ((y.map (algebraMap N S)).comap (algebraMap N S)).primeCompl = y.primeCompl := by
      ext x
      simp only [Ideal.mem_primeCompl_iff, hc]
    change IsLocalization y.primeCompl T
    rw [← hsub]
    exact this
  let e : T ≃ₐ[N] Localization.AtPrime y := IsLocalization.algEquiv y.primeCompl T _
  exact Algebra.FormallySmooth.of_equiv (e.restrictScalars R')

theorem isStandardSmoothOfRelativeDimension_one {R' Nr F : Type} [CommRing R'] [Nontrivial R']
    [CommRing Nr] [Nontrivial Nr] [Algebra R' Nr] [Algebra.IsStandardSmooth R' Nr] [Field F]
    [Algebra Nr F] [Algebra R' F] [IsScalarTower R' Nr F] [Algebra.FormallyEtale Nr F]
    [Algebra R'[X] F] [IsScalarTower R' R'[X] F] [Algebra.FormallyEtale R'[X] F] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R' Nr := by
  have := isStandardSmoothOfRelativeDimension_polynomial R'
  have hX : Module.rank R'[X] Ω[R'[X]⁄R'] = 1 := by
    exact_mod_cast Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1
  have : Algebra.IsStandardSmooth R' R'[X] :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have h1 : Module.rank Nr Ω[Nr⁄R'] = Module.rank F Ω[F⁄R'] := by
    rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R' Nr F).rank_eq,
      Module.rank_baseChange, Cardinal.lift_id]
  have h2 : Module.rank F Ω[F⁄R'] = 1 := by
    rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R' R'[X] F).rank_eq,
      Module.rank_baseChange, Cardinal.lift_id, hX]
  refine (Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth 1).mpr ?_
  rw [h1, h2]
  rfl

end SmoothAt

section ChartSmooth

attribute [local instance] Polynomial.algebra

variable {R' K' T : Type} [CommRing R'] [IsDomain R'] [Field K'] [Algebra R' K']
  [IsFractionRing R' K'] [CommRing T] [IsDomain T] [Algebra R'[X] T] [Algebra R' T]
  [IsScalarTower R' R'[X] T] [Algebra.Etale R'[X] T]

theorem isFractionRing_away_integralClosure (g : R'[X])
    (hgi : ∀ t : T, ∃ k : ℕ, IsIntegral R'[X] (algebraMap R'[X] T g ^ k * t))
    (hg0 : algebraMap R'[X] T g ≠ 0) (r : integralClosure R'[X] T)
    [Algebra (Localization.Away r) (FractionRing T)]
    (hcomp : ∀ n : integralClosure R'[X] T, algebraMap (Localization.Away r) (FractionRing T)
      (algebraMap _ (Localization.Away r) n) = algebraMap T (FractionRing T) n) :
    IsFractionRing (Localization.Away r) (FractionRing T) := by
  have hinjT := IsFractionRing.injective T (FractionRing T)
  have hinj : Function.Injective (algebraMap (Localization.Away r) (FractionRing T)) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨⟨n, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) x
    have hspec := IsLocalization.mk'_spec (Localization.Away r) n s
    have h0 : algebraMap T (FractionRing T) n = 0 := by
      rw [← hcomp, ← hspec, map_mul, hx, zero_mul]
    rw [← map_zero (algebraMap T _), hinjT.eq_iff] at h0
    have : n = 0 := Subtype.ext h0
    subst this
    exact IsLocalization.mk'_zero _
  have : FaithfulSMul (Localization.Away r) (FractionRing T) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have hgN : ∀ t : T, ∃ (k : ℕ) (n : integralClosure R'[X] T), (n : T) = algebraMap R'[X] T g ^ k * t := fun t ↦ by
    obtain ⟨k, hk⟩ := hgi t
    exact ⟨k, ⟨_, hk⟩, rfl⟩
  have hgmem : algebraMap R'[X] T g ∈ integralClosure R'[X] T := isIntegral_algebraMap
  refine IsFractionRing.of_field _ _ fun z ↦ ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := T) z
  obtain ⟨k1, n1, h1⟩ := hgN a
  obtain ⟨k2, n2, h2⟩ := hgN b
  refine ⟨algebraMap (integralClosure R'[X] T) _ (⟨_, (integralClosure R'[X] T).pow_mem hgmem k2⟩ * n1),
    algebraMap (integralClosure R'[X] T) _ (⟨_, (integralClosure R'[X] T).pow_mem hgmem k1⟩ * n2), ?_⟩
  rw [hcomp, hcomp]
  change _ = algebraMap T (FractionRing T) (algebraMap R'[X] T g ^ k2 * n1) /
    algebraMap T (FractionRing T) (algebraMap R'[X] T g ^ k1 * n2)
  rw [h1, h2]
  have hG : algebraMap T (FractionRing T) (algebraMap R'[X] T g) ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap T _), hinjT.eq_iff]
    exact hg0
  have hb' : algebraMap T (FractionRing T) b ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap T _), hinjT.eq_iff]
    exact nonZeroDivisors.ne_zero hb
  simp only [map_mul, map_pow]
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ hG) (mul_ne_zero (pow_ne_zero _ hG) hb')),
    div_mul_eq_mul_div, div_eq_iff hb']
  ring

end ChartSmooth

end WeilConjectures.TraceFormula.Finiteness


