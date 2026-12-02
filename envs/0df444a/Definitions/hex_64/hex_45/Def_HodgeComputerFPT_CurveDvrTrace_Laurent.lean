-- Prove2me | Definitions.hex_64.hex_45.Def_HodgeComputerFPT_CurveDvrTrace_Laurent
-- name    : HodgeComputerFPT_CurveDvrTrace_Laurent
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:05:44.615669+00:00
-- url     : https://prove2.me/theorems/6445ae3b-bc57-5e30-80df-eb9806ba4489
-- title:
--   HodgeComputer definitions: CurveDvrTrace Laurent
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_CurveDvrTrace_Laurent` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCurveDvrTrace.lean

import Definitions.hex_74.hex_83.Def_HodgeComputerFPT_CurveDvrTrace_Base
import Theorems.hex_9f.hex_a2.Thm_HodgeComputer_FourPlusTwoResidual_Proof_curveDvrTrace_ufd_regular

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial LaurentPolynomial nonZeroDivisors DirectSum
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section LaurentTwoForms

variable {K D : Type u} [CommRing K] [CommRing D] [Algebra K D]

private lemma isScalarTower_poly_laurent : IsScalarTower K D[X] D[T;T⁻¹] :=
  IsScalarTower.of_algebraMap_eq fun k => by
    change algebraMap K D[T;T⁻¹] k = Polynomial.toLaurent (Polynomial.C (algebraMap K D k))
    rw [Polynomial.toLaurent_C, LaurentPolynomial.algebraMap_apply]

private def polyCoeffDerivFun (dS : Derivation K D D) (P : D[X]) : D[X] :=
  P.sum fun n d => Polynomial.monomial n (dS d)

private lemma polyCoeffDerivFun_coeff (dS : Derivation K D D) (P : D[X]) (m : ℕ) :
    (polyCoeffDerivFun dS P).coeff m = dS (P.coeff m) := by
  unfold polyCoeffDerivFun
  rw [Polynomial.sum_def]
  have hsum : ∀ s : Finset ℕ,
      (∑ n ∈ s, Polynomial.monomial n (dS (P.coeff n))).coeff m =
        if m ∈ s then dS (P.coeff m) else 0 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Polynomial.coeff_monomial]
      by_cases hma : m = a
      · subst hma; simp [ha]
      · simp [hma, Ne.symm hma]
  rw [hsum]
  split_ifs with hm
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hm, map_zero]

/-- Coefficient-wise extension of a `K`-derivation `dS : D → D` to `D[X] → D[X]`. -/
def polyCoeffDeriv (dS : Derivation K D D) : Derivation K D[X] D[X] where
  toFun := polyCoeffDerivFun dS
  map_add' P Q := by
    ext n
    rw [polyCoeffDerivFun_coeff, Polynomial.coeff_add, Polynomial.coeff_add,
      polyCoeffDerivFun_coeff, polyCoeffDerivFun_coeff, map_add]
  map_smul' k P := by
    ext n
    rw [RingHom.id_apply, polyCoeffDerivFun_coeff, Polynomial.coeff_smul,
      Polynomial.coeff_smul, polyCoeffDerivFun_coeff, dS.map_smul]
  map_one_eq_zero' := by
    ext n
    change (polyCoeffDerivFun dS 1).coeff n = (0 : D[X]).coeff n
    rw [polyCoeffDerivFun_coeff, Polynomial.coeff_one, Polynomial.coeff_zero]
    split_ifs <;> simp
  leibniz' P Q := by
    ext n
    change (polyCoeffDerivFun dS (P * Q)).coeff n =
      (P * polyCoeffDerivFun dS Q + Q * polyCoeffDerivFun dS P).coeff n
    rw [polyCoeffDerivFun_coeff, Polynomial.coeff_add, mul_comm Q (polyCoeffDerivFun dS P),
      Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [polyCoeffDerivFun_coeff, polyCoeffDerivFun_coeff, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, mul_comm (Q.coeff ij.2)]

lemma polyCoeffDeriv_coeff (dS : Derivation K D D) (P : D[X]) (n : ℕ) :
    (polyCoeffDeriv dS P).coeff n = dS (P.coeff n) :=
  polyCoeffDerivFun_coeff dS P n

lemma polyCoeffDeriv_C (dS : Derivation K D D) (d : D) :
    polyCoeffDeriv dS (Polynomial.C d) = Polynomial.C (dS d) := by
  ext n
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

lemma polyCoeffDeriv_X (dS : Derivation K D D) :
    polyCoeffDeriv dS (Polynomial.X : D[X]) = 0 := by
  ext n
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

/-- `z`-derivative `d/dX` on `D[X]` as a `K`-derivation. -/
def polyZDeriv : Derivation K D[X] D[X] where
  toFun := Polynomial.derivative
  map_add' P Q := Polynomial.derivative_add
  map_smul' k P := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    have hC : algebraMap K D[X] k = Polynomial.C (algebraMap K D k) := rfl
    rw [hC, Polynomial.derivative_C_mul]
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' P Q := by
    change Polynomial.derivative (P * Q) = P • Polynomial.derivative Q + Q • Polynomial.derivative P
    simp only [Polynomial.derivative_mul, smul_eq_mul]
    ring

/-- Explicit 2-element `D[X]`-basis `{ds, dX}` of `Ω^1_{D[X]/K}` from a rank-1 `D`-basis `bD` of
`Ω^1_{D/K}`. -/
def polyKaehlerEquiv (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    KaehlerDifferential K D[X] ≃ₗ[D[X]] (Fin 2 → D[X]) := by
  let derS : Derivation K D D := (bD.coord 0).compDer (KaehlerDifferential.D K D)
  let derPair : Derivation K D[X] (Fin 2 → D[X]) :=
    { toFun := fun P i => if i = 0 then polyCoeffDeriv derS P else polyZDeriv (K := K) (D := D) P
      map_add' := fun P Q => by
        funext i
        change (if i = 0 then polyCoeffDeriv derS (P + Q) else polyZDeriv (K := K) (D := D) (P + Q)) =
          (if i = 0 then polyCoeffDeriv derS P else polyZDeriv (K := K) (D := D) P) +
          (if i = 0 then polyCoeffDeriv derS Q else polyZDeriv (K := K) (D := D) Q)
        split_ifs
        · exact map_add (polyCoeffDeriv derS) P Q
        · exact map_add (polyZDeriv (K := K) (D := D)) P Q
      map_smul' := fun k P => by
        funext i
        change (if i = 0 then polyCoeffDeriv derS (k • P) else polyZDeriv (K := K) (D := D) (k • P)) =
          k • (if i = 0 then polyCoeffDeriv derS P else polyZDeriv (K := K) (D := D) P)
        split_ifs
        · exact (polyCoeffDeriv derS).map_smul k P
        · exact (polyZDeriv (K := K) (D := D)).map_smul k P
      map_one_eq_zero' := by
        funext i
        change (if i = 0 then polyCoeffDeriv derS 1 else polyZDeriv (K := K) (D := D) 1) = 0
        split_ifs
        · exact Derivation.map_one_eq_zero (polyCoeffDeriv derS)
        · exact Derivation.map_one_eq_zero (polyZDeriv (K := K) (D := D))
      leibniz' := fun P Q => by
        funext i
        change (if i = 0 then polyCoeffDeriv derS (P * Q) else polyZDeriv (K := K) (D := D) (P * Q)) =
          P • (if i = 0 then polyCoeffDeriv derS Q else polyZDeriv (K := K) (D := D) Q) +
          Q • (if i = 0 then polyCoeffDeriv derS P else polyZDeriv (K := K) (D := D) P)
        split_ifs
        · exact Derivation.leibniz (polyCoeffDeriv derS) P Q
        · exact Derivation.leibniz (polyZDeriv (K := K) (D := D)) P Q }
  let fwd : KaehlerDifferential K D[X] →ₗ[D[X]] (Fin 2 → D[X]) := derPair.liftKaehlerDifferential
  let ds : KaehlerDifferential K D[X] := KaehlerDifferential.map K K D D[X] (bD 0)
  let dz : KaehlerDifferential K D[X] := KaehlerDifferential.D K D[X] Polynomial.X
  let bwd : (Fin 2 → D[X]) →ₗ[D[X]] KaehlerDifferential K D[X] :=
    { toFun := fun v => v 0 • ds + v 1 • dz
      map_add' := fun u v => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun P v => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add] }
  have hD_C : ∀ d : D, KaehlerDifferential.D K D[X] (Polynomial.C d) =
      Polynomial.C (derS d) • ds := by
    intro d
    have hd : KaehlerDifferential.D K D d = derS d • bD 0 := by
      have hrep := bD.sum_repr (KaehlerDifferential.D K D d)
      rw [Fin.sum_univ_one] at hrep
      exact hrep.symm
    have h1 : KaehlerDifferential.D K D[X] (Polynomial.C d) =
        KaehlerDifferential.map K K D D[X] (KaehlerDifferential.D K D d) :=
      (KaehlerDifferential.map_D K K D D[X] d).symm
    rw [h1, hd, map_smul, ← algebraMap_smul D[X] (derS d)]
    rfl
  have hleft : ∀ ω : KaehlerDifferential K D[X], bwd (fwd ω) = ω := by
    intro ω
    have hmem : ω ∈ Submodule.span D[X] (Set.range (KaehlerDifferential.D K D[X])) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨P, rfl⟩
      dsimp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Derivation.liftKaehlerDifferential_comp_D]
      change polyCoeffDeriv derS P • ds + Polynomial.derivative P • dz = KaehlerDifferential.D K D[X] P
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ h₁ h₂ =>
        simp only [map_add, add_smul, ← h₁, ← h₂]
        abel
      | monomial n d =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Derivation.leibniz (KaehlerDifferential.D K D[X]),
          hD_C d, Derivation.leibniz_pow]
        have hpc : polyCoeffDeriv derS (Polynomial.C d * Polynomial.X ^ n) =
            Polynomial.C (derS d) * Polynomial.X ^ n := by
          ext m
          rw [polyCoeffDeriv_coeff, Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.C_mul_X_pow_eq_monomial]
          by_cases hnm : n = m <;> simp [hnm, Polynomial.coeff_monomial]
        rw [hpc]
        cases n with
        | zero =>
          simp only [pow_zero, mul_one, zero_smul, smul_zero, one_smul, Polynomial.derivative_C,
            add_zero, zero_add]
        | succ k =>
          have hder : Polynomial.derivative (Polynomial.C d * Polynomial.X ^ (k + 1)) =
              Polynomial.C d * ((k + 1 : ℕ) • Polynomial.X ^ k) := by
            rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, nsmul_eq_mul]
            simp
          rw [hder, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul D[X] (k + 1),
            ← Nat.cast_smul_eq_nsmul D[X] (k + 1)]
          change (Polynomial.C (derS d) * Polynomial.X ^ (k + 1)) • ds +
              (Polynomial.C d * (((k + 1 : ℕ) : D[X]) • Polynomial.X ^ k)) • dz =
            Polynomial.C d • ((k + 1 : ℕ) : D[X]) • Polynomial.X ^ k • dz +
              Polynomial.X ^ (k + 1) • Polynomial.C (derS d) • ds
          rw [smul_eq_mul, smul_smul, smul_smul, smul_smul, mul_comm (Polynomial.C (derS d)), add_comm]
          congr 2
          ring
    · simp
    · intro u v _ _ hu hv; simp [map_add, hu, hv]
    · intro P u _ hu; simp [map_smul, hu]
  have hright : ∀ v : Fin 2 → D[X], fwd (bwd v) = v := by
    intro v
    have hds : fwd ds = fun i => if i = 0 then 1 else 0 := by
      have hmap : ∀ η : KaehlerDifferential K D,
          fwd (KaehlerDifferential.map K K D D[X] η) =
            fun i => if i = 0 then Polynomial.C (bD.coord 0 η) else 0 := by
        intro η
        have hη : η ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hη
        · rintro _ ⟨d, rfl⟩
          rw [KaehlerDifferential.map_D]
          dsimp only [fwd]
          rw [Derivation.liftKaehlerDifferential_comp_D]
          funext i
          change (if i = 0 then polyCoeffDeriv derS (Polynomial.C d)
            else polyZDeriv (K := K) (D := D) (Polynomial.C d)) =
            if i = 0 then Polynomial.C (bD.coord 0 (KaehlerDifferential.D K D d)) else 0
          split_ifs
          · exact polyCoeffDeriv_C derS d
          · exact Polynomial.derivative_C
        · funext i; simp
        · intro u₁ u₂ _ _ h₁ h₂
          rw [map_add, map_add, h₁, h₂, map_add, map_add]
          funext i; dsimp only [Pi.add_apply]; split_ifs <;> simp
        · intro d u _ hu
          rw [map_smul, ← algebraMap_smul D[X] d, map_smul, hu, map_smul]
          funext i
          dsimp only [Pi.smul_apply, smul_eq_mul]
          split_ifs
          · simp
          · simp
      rw [hmap (bD 0)]
      funext i
      split_ifs
      · simp [Module.Basis.coord_apply, Module.Basis.repr_self]
      · rfl
    have hdz : fwd dz = fun i => if i = 0 then 0 else 1 := by
      dsimp only [fwd, dz]
      rw [Derivation.liftKaehlerDifferential_comp_D]
      funext i
      change (if i = 0 then polyCoeffDeriv derS Polynomial.X
        else polyZDeriv (K := K) (D := D) Polynomial.X) = if i = 0 then 0 else 1
      split_ifs
      · exact polyCoeffDeriv_X derS
      · exact Polynomial.derivative_X
    change fwd (v 0 • ds + v 1 • dz) = v
    rw [map_add, map_smul, map_smul, hds, hdz]
    funext i
    fin_cases i <;> simp
  exact LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)

/-- The 2-element `D[X]`-basis `{ds, dX}` of `Ω^1_{D[X]/K}`. -/
def polyKaehlerBasis (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    Module.Basis (Fin 2) D[X] (KaehlerDifferential K D[X]) :=
  Module.Basis.ofEquivFun (polyKaehlerEquiv bD)

lemma polyKaehlerBasis_zero (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    polyKaehlerBasis bD 0 = KaehlerDifferential.map K K D D[X] (bD 0) := by
  have hcoe := congrFun (Module.Basis.coe_ofEquivFun (polyKaehlerEquiv bD)) 0
  change polyKaehlerBasis bD 0 = (polyKaehlerEquiv bD).symm (Pi.single 0 1) at hcoe
  rw [hcoe]
  change (Pi.single (M := fun _ : Fin 2 => D[X]) 0 1 0) • KaehlerDifferential.map K K D D[X] (bD 0) +
    (Pi.single (M := fun _ : Fin 2 => D[X]) 0 1 1) • KaehlerDifferential.D K D[X] Polynomial.X = _
  simp

lemma polyKaehlerBasis_one (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    polyKaehlerBasis bD 1 = KaehlerDifferential.D K D[X] Polynomial.X := by
  have hcoe := congrFun (Module.Basis.coe_ofEquivFun (polyKaehlerEquiv bD)) 1
  change polyKaehlerBasis bD 1 = (polyKaehlerEquiv bD).symm (Pi.single 1 1) at hcoe
  rw [hcoe]
  change (Pi.single (M := fun _ : Fin 2 => D[X]) 1 1 0) • KaehlerDifferential.map K K D D[X] (bD 0) +
    (Pi.single (M := fun _ : Fin 2 => D[X]) 1 1 1) • KaehlerDifferential.D K D[X] Polynomial.X = _
  simp

/-- Canonical `K`-algebra embedding `D[X] →ₐ[K] D[T;T⁻¹]` sending `X ↦ T 1`. -/
def toLaurentAlgHom (K D : Type u) [CommRing K] [CommRing D] [Algebra K D] :
    D[X] →ₐ[K] D[T;T⁻¹] :=
  letI : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  IsScalarTower.toAlgHom K D[X] D[T;T⁻¹]

/-- Canonical `K`-algebra embedding `D[X] →ₐ[K] D[T;T⁻¹]` sending `X ↦ T (-1)` (the chart at `∞`!). -/
def toLaurentInvAlgHom (K D : Type u) [CommRing K] [CommRing D] [Algebra K D] :
    D[X] →ₐ[K] D[T;T⁻¹] :=
  (Polynomial.aeval (LaurentPolynomial.T (-1) : D[T;T⁻¹])).restrictScalars K

lemma toLaurentInvAlgHom_C (d : D) :
    toLaurentInvAlgHom K D (Polynomial.C d) = LaurentPolynomial.C d := by
  change Polynomial.aeval (LaurentPolynomial.T (-1) : D[T;T⁻¹]) (Polynomial.C d) = _
  rw [Polynomial.aeval_C, LaurentPolynomial.C_eq_algebraMap]

lemma toLaurentInvAlgHom_X :
    toLaurentInvAlgHom K D Polynomial.X = LaurentPolynomial.T (-1) := by
  simp [toLaurentInvAlgHom]

/-- The 2-element `D[T;T⁻¹]`-basis `{ds, dz}` of `Ω^1_{D[T;T⁻¹]/K}`. -/
def laurentKaehlerBasis (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    Module.Basis (Fin 2) D[T;T⁻¹] (KaehlerDifferential K D[T;T⁻¹]) := by
  haveI : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  have : Algebra.FormallyEtale D[X] D[T;T⁻¹] :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := D[T;T⁻¹]) (Submonoid.powers (Polynomial.X : D[X]))
  exact ((polyKaehlerBasis bD).baseChange D[T;T⁻¹]).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K D[X] D[T;T⁻¹])

lemma laurentKaehlerBasis_zero (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    laurentKaehlerBasis bD 0 = KaehlerDifferential.map K K D D[T;T⁻¹] (bD 0) := by
  have : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  have : Algebra.FormallyEtale D[X] D[T;T⁻¹] :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := D[T;T⁻¹]) (Submonoid.powers (Polynomial.X : D[X]))
  dsimp only [laurentKaehlerBasis]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, polyKaehlerBasis_zero]
  have hmap : ∀ η : KaehlerDifferential K D,
      KaehlerDifferential.map K K D[X] D[T;T⁻¹] (KaehlerDifferential.map K K D D[X] η) =
        KaehlerDifferential.map K K D D[T;T⁻¹] η := by
    intro η
    have hmem : η ∈ Submodule.span D (Set.range (KaehlerDifferential.D K D)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨d, rfl⟩
      rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D]
      change KaehlerDifferential.D K D[T;T⁻¹] (Polynomial.toLaurent (Polynomial.C d)) =
        KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.C d)
      rw [Polynomial.toLaurent_C]
    · simp
    · intro u v _ _ hu hv; simp [map_add, hu, hv]
    · intro d u _ hu
      rw [map_smul, ← algebraMap_smul D[X] d, map_smul, hu]
      have hC : algebraMap D[X] D[T;T⁻¹] (algebraMap D D[X] d) = algebraMap D D[T;T⁻¹] d := by
        change Polynomial.toLaurent (Polynomial.C d) = LaurentPolynomial.C d
        exact Polynomial.toLaurent_C d
      rw [map_smul, ← algebraMap_smul D[T;T⁻¹] (algebraMap D D[X] d), hC, algebraMap_smul]
  exact hmap (bD 0)

lemma laurentKaehlerBasis_one (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    laurentKaehlerBasis bD 1 = KaehlerDifferential.D K D[T;T⁻¹] (LaurentPolynomial.T 1) := by
  have : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  have : Algebra.FormallyEtale D[X] D[T;T⁻¹] :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := D[T;T⁻¹]) (Submonoid.powers (Polynomial.X : D[X]))
  dsimp only [laurentKaehlerBasis]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, polyKaehlerBasis_one,
    KaehlerDifferential.map_D]
  exact congrArg (KaehlerDifferential.D K D[T;T⁻¹]) Polynomial.toLaurent_X

/-- Unique 2-element subset `{0, 1}` of `Fin 2`. -/
private def fin2Top : Set.powersetCard (Fin 2) 2 := ⟨Finset.univ, Fintype.card_fin 2⟩

private lemma powersetCard_fin2_eq (s : Set.powersetCard (Fin 2) 2) : s = fin2Top := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card s.1 (by simp)

private lemma fin2_ofFinEmb_symm_eq (i : Fin 2) :
    Set.powersetCard.ofFinEmbEquiv.symm fin2Top i = i := by
  have h : ∀ g : Fin 2 ↪o Fin 2, ∀ j : Fin 2, g j = j := by
    intro g j
    have h01 : (g 0).val < (g 1).val := g.strictMono (by decide : (0 : Fin 2) < 1)
    have h0lt : (g 0).val < 2 := (g 0).isLt
    have h1lt : (g 1).val < 2 := (g 1).isLt
    have hj : j = 0 ∨ j = 1 := by
      fin_cases j
      · left; rfl
      · right; rfl
    rcases hj with rfl | rfl
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
  exact h _ i

/-- The canonical 2-form generator `ds ∧ dz ∈ Ω^2_{D[T;T⁻¹]/K}`. -/
def laurentVolumeForm (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    deRhamModule K D[T;T⁻¹] 2 :=
  (laurentKaehlerBasis bD).exteriorPower 2 fin2Top

lemma laurentVolumeForm_coe (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    (laurentVolumeForm bD).1 =
      ExteriorAlgebra.ι D[T;T⁻¹] (laurentKaehlerBasis bD 0) *
      ExteriorAlgebra.ι D[T;T⁻¹] (laurentKaehlerBasis bD 1) := by
  unfold laurentVolumeForm
  rw [exteriorPower.basis_apply]
  change ExteriorAlgebra.ιMulti D[T;T⁻¹] 2
    (fun i => laurentKaehlerBasis bD (Set.powersetCard.ofFinEmbEquiv.symm fin2Top i)) = _
  simp only [fin2_ofFinEmb_symm_eq, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- Canonical `D[T;T⁻¹]`-linear isomorphism `Ω^2_{D[T;T⁻¹]/K} ≃ₗ[D[T;T⁻¹]] D[T;T⁻¹]` identifying
`P · (ds ∧ dz) ↔ P`. -/
def laurentTwoFormEquiv (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    deRhamModule K D[T;T⁻¹] 2 ≃ₗ[D[T;T⁻¹]] D[T;T⁻¹] :=
  let b2 := (laurentKaehlerBasis bD).exteriorPower 2
  { toFun := b2.coord fin2Top
    map_add' := map_add _
    map_smul' := map_smul _
    invFun := fun P => P • laurentVolumeForm bD
    left_inv := fun ω => by
      have hrep := b2.sum_repr ω
      have huniv : (Finset.univ : Finset (Set.powersetCard (Fin 2) 2)) = {fin2Top} := by
        ext s; simp [powersetCard_fin2_eq s]
      rw [huniv, Finset.sum_singleton] at hrep
      exact hrep
    right_inv := fun P => by
      change b2.coord fin2Top (P • b2 fin2Top) = P
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] }

@[simp]
lemma laurentTwoFormEquiv_symm_apply (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (P : D[T;T⁻¹]) :
    (laurentTwoFormEquiv bD).symm P = P • laurentVolumeForm bD := rfl

private lemma laurent_coeff_C_mul (d : D) (P : D[T;T⁻¹]) (n : ℤ) :
    (LaurentPolynomial.C d * P).coeff n = d * P.coeff n := by
  have h : LaurentPolynomial.C d * P = d • P := by
    rw [LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def]
  rw [h, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The `D`-linear Laurent `z⁻¹`-residue map `Ω^2_{D[T;T⁻¹]/K} →ₗ[D] Ω^1_{D/K}`,
sending `P · (ds ∧ dz) ↦ -(coeff_{-1} P) · ds`. -/
def laurentRes (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    deRhamModule K D[T;T⁻¹] 2 →ₗ[D] deRhamModule K D 1 where
  toFun ω :=
    -(((laurentTwoFormEquiv bD ω).coeff (-1)) •
      (⟨ExteriorAlgebra.ι D (bD 0), by simp⟩ : deRhamModule K D 1))
  map_add' ω₁ ω₂ := by
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, neg_add]
  map_smul' d ω := by
    have hsm : laurentTwoFormEquiv bD (d • ω) = LaurentPolynomial.C d * laurentTwoFormEquiv bD ω := by
      have h1 : d • ω = LaurentPolynomial.C d • ω := by
        rw [LaurentPolynomial.C_eq_algebraMap, algebraMap_smul]
      rw [h1, map_smul, smul_eq_mul]
    simp only [RingHom.id_apply]
    rw [hsm, laurent_coeff_C_mul, mul_smul, smul_neg]

lemma laurentRes_apply (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (P : D[T;T⁻¹]) :
    laurentRes bD (P • laurentVolumeForm bD) =
      -(P.coeff (-1) • (⟨ExteriorAlgebra.ι D (bD 0), by simp⟩ : deRhamModule K D 1)) := by
  have h1 : laurentTwoFormEquiv bD (P • laurentVolumeForm bD) = P :=
    (laurentTwoFormEquiv bD).apply_symm_apply P
  simp only [laurentRes, LinearMap.coe_mk, AddHom.coe_mk, h1]

end LaurentTwoForms

section LaurentTraceRegularity

/-- **Laurent 2-Form Trace Regularity (`trace_twoForm_regular_laurent`):**
For a char-0 field `K`, any UFD `D` over `K` with rank-1 Kähler module `Ω^1_{D/K}` (in particular
any char-0 DVR `O_v` with uniformizer `s` or its fraction field `L = Frac(O_v)`), `A = D[T;T⁻¹]`,
fraction field `F = Frac(A)`, finite field extension `M / F`, and any integral `A`-algebra `B`
mapping into `M`, every `θ ∈ Ω^2_{B/K}` satisfies
`deRhamTrace K F M 2 (map θ) ∈ range (Ω^2_{A/K} → Ω^2_{F/K})`. -/
theorem trace_twoForm_regular_laurent
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ : deRhamModule K B 2) :
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have : Algebra.IsSeparable F M := inferInstance
    deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ) ∈
      LinearMap.range (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2) := by
  have : IsScalarTower K D[X] D[T;T⁻¹] := isScalarTower_poly_laurent (K := K) (D := D)
  have : Module.Free D[X] (KaehlerDifferential K D[X]) :=
    Module.Free.of_basis (polyKaehlerBasis bD)
  exact HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_ufd_regular (K := K) (A₀ := D[X]) (A := D[T;T⁻¹]) (F := F) (M := M)
    (g := Polynomial.X) Polynomial.X_ne_zero B 2 θ

/-- Injectivity of `Ω^2_{D[T;T⁻¹]/K} → Ω^2_{F/K}` when `F = Frac(D[T;T⁻¹])`. -/
lemma deRhamMap_laurent_two_injective
    {K D F : Type u} [CommRing K] [CommRing D] [IsDomain D] [Field F]
    [Algebra K D] [Algebra K F] [Algebra D[T;T⁻¹] F]
    [IsScalarTower K D[T;T⁻¹] F] [IsFractionRing D[T;T⁻¹] F]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    Function.Injective (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2) := by
  let b2 := (laurentKaehlerBasis bD).exteriorPower 2
  intro ω₁ ω₂ hEq
  have hcoord : ∀ i, (deRhamBasisFraction (F := F) 2 b2).coord i
      (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 ω₁) =
      (deRhamBasisFraction (F := F) 2 b2).coord i
      (deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 ω₂) := fun i => congrArg _ hEq
  apply b2.ext_elem
  intro i
  apply IsFractionRing.injective D[T;T⁻¹] F
  simpa [deRhamBasisFraction_coord_map (F := F) 2 b2] using hcoord i

/-- **Regular Laurent Trace Residue:** Extract the unique preimage of `Tr_{M/F}(map θ)` in
`Ω^2_{D[T;T⁻¹]/K}` and take its `z⁻¹`-residue `-coeff_{-1}(Tr(θ)) · ds ∈ Ω^1_{D/K}`. -/
def laurentTraceRes
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ : deRhamModule K B 2) : deRhamModule K D 1 :=
  laurentRes bD (Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F)
    (M := M) bD B θ))

lemma laurentTraceRes_spec
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ : deRhamModule K B 2) (η : deRhamModule K D[T;T⁻¹] 2)
    (hη : have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
          have : Algebra.IsSeparable F M := inferInstance
          deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 η =
            deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ)) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ = laurentRes bD η := by
  have hch := Classical.choose_spec (trace_twoForm_regular_laurent (K := K) (D := D) (F := F)
    (M := M) bD B θ)
  have heq : Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F)
      (M := M) bD B θ) = η :=
    deRhamMap_laurent_two_injective (K := K) (D := D) (F := F) bD (hch.trans hη.symm)
  exact congrArg (laurentRes bD) heq

lemma laurentTraceRes_add
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ₁ θ₂ : deRhamModule K B 2) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B (θ₁ + θ₂) =
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ₁ +
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ₂ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  let η₁ := Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ₁)
  let η₂ := Classical.choose (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ₂)
  have h₁ : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 η₁ =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ₁) :=
    Classical.choose_spec (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ₁)
  have h₂ : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 η₂ =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 θ₂) :=
    Classical.choose_spec (trace_twoForm_regular_laurent (K := K) (D := D) (F := F) (M := M) bD B θ₂)
  have hadd : deRhamMap (IsScalarTower.toAlgHom K D[T;T⁻¹] F) 2 (η₁ + η₂) =
      deRhamTrace K F M 2 (deRhamMap (IsScalarTower.toAlgHom K B M) 2 (θ₁ + θ₂)) := by
    rw [map_add, h₁, h₂, map_add, map_add]
  rw [laurentTraceRes_spec bD B (θ₁ + θ₂) (η₁ + η₂) hadd, map_add]
  rfl

lemma laurentTraceRes_sub
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (B : Type u) [CommRing B] [Algebra K B] [Algebra D[T;T⁻¹] B] [Algebra B M]
    [IsScalarTower K D[T;T⁻¹] B] [IsScalarTower K B M] [IsScalarTower D[T;T⁻¹] B M]
    [Algebra.IsIntegral D[T;T⁻¹] B]
    (θ₁ θ₂ : deRhamModule K B 2) :
    laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B (θ₁ - θ₂) =
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ₁ -
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD B θ₂ := by
  have h := laurentTraceRes_add (K := K) (D := D) (F := F) (M := M) bD B (θ₁ - θ₂) θ₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

end LaurentTraceRegularity

section LaurentBaseChange

/-- Base-change of a rank-1 `D`-basis `bD` of `Ω^1_{D/K}` along a formally étale extension
`D → L` (in particular `D → Frac(D)`). -/
def baseChangeKaehlerBasis {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [Algebra.FormallyEtale D L]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    Module.Basis (Fin 1) L (KaehlerDifferential K L) :=
  (bD.baseChange L).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K D L)

lemma baseChangeKaehlerBasis_zero {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [Algebra.FormallyEtale D L]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    baseChangeKaehlerBasis bD 0 = KaehlerDifferential.map K K D L (bD 0) := by
  dsimp only [baseChangeKaehlerBasis]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]

/-- Canonical `K`-algebra coefficient base-change `D[T;T⁻¹] →ₐ[K] L[T;T⁻¹]`. -/
def laurentBaseChangeAlgHom (K D L : Type u) [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] :
    D[T;T⁻¹] →ₐ[K] L[T;T⁻¹] :=
  AddMonoidAlgebra.mapAlgHom ℤ (IsScalarTower.toAlgHom K D L)

lemma laurentBaseChangeAlgHom_C {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] (d : D) :
    laurentBaseChangeAlgHom K D L (LaurentPolynomial.C d) =
      LaurentPolynomial.C (algebraMap D L d) := by
  change AddMonoidAlgebra.mapAlgHom ℤ (IsScalarTower.toAlgHom K D L) (AddMonoidAlgebra.single 0 d) =
    AddMonoidAlgebra.single 0 (algebraMap D L d)
  rw [AddMonoidAlgebra.mapAlgHom_single]
  rfl

lemma laurentBaseChangeAlgHom_T {K D L : Type u} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L] (n : ℤ) :
    laurentBaseChangeAlgHom K D L (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  change AddMonoidAlgebra.mapAlgHom ℤ (IsScalarTower.toAlgHom K D L) (AddMonoidAlgebra.single n 1) =
    AddMonoidAlgebra.single n 1
  rw [AddMonoidAlgebra.mapAlgHom_single, map_one]

end LaurentBaseChange

end FptCech


