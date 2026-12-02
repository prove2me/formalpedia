-- Prove2me | Definitions.hex_74.hex_83.Def_HodgeComputerFPT_CurveDvrTrace_Base
-- name    : HodgeComputerFPT_CurveDvrTrace_Base
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:03:23.370209+00:00
-- url     : https://prove2.me/theorems/74833eb7-f6df-5324-8fad-be1d764b7ace
-- title:
--   FptCurveDvrTrace: Char-0 DVR Trace Regularity, Laurent Residues & 2-Open Affine Bridge
-- statement:
--   Over an arbitrary characteristic-0 base
--   field `K`, establishing:
--   1. **Canonical field-trace pushforward on Kähler `p`-forms** `deRhamTrace K F M p` for finite
--   separable extensions `M / F`, and **Char-0 DVR Trace Regularity** (`dvr_trace_deRham_regular`):
--   for any char-0 DVR `R` over `K` with free `Ω^1_{R/K}` and `B` an integral closure of `R` in `M`,
--   `deRhamTrace K F M p (map θ)` lies in `range (deRhamMap (R → F) p)` for every `θ ∈ Ω^p_{B/K}`.
--   2. **Height-1 prime intersection for UFDs & Laurent rings** (`ufd_away_trace_deRham_regular`,
--   `trace_twoForm_regular_laurent`, `laurentRes`): for a char-0 DVR `O_v` over `K` with rank-1
--   Kähler module `Ω^1_{O_v/K} = O_v · ds` and `A = O_v[z, z⁻¹]`, every `θ ∈ Ω^2_{B/K}` (with `B`
--   integral over `A` in a finite extension `M / Frac(A)`) has regular trace in `Ω^2_{A/K}`, and
--   extracting `-coeff_{-1}(Tr(θ)) · ds` yields a regular 1-form in `Ω^1_{O_v/K}` vanishing on
--   forms from `O_v[z]` and `O_v[z⁻¹]`.
--   3. **2-Open Affine Acyclicity Bridge & Infinite-Field Linear Projection**
--   (`regular_residue_of_finite_P1_cover`, `exists_disjoint_line_P3`): refining any finite-cover
--   Čech 1-cocycle `ω ∈ Z¹(W, Ω²)` across a 2-open affine cover `U₀, U∞`...
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCurveDvrTrace.lean

import Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core
import Definitions.hex_8e.hex_cf.Def_HodgeComputerFormal_CechDeRham_LocalAPI
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# FptCurveDvrTrace: Char-0 DVR Trace Regularity, Laurent Residues & 2-Open Affine Bridge

Over an arbitrary characteristic-0 base
field `K`, establishing:
1. **Canonical field-trace pushforward on Kähler `p`-forms** `deRhamTrace K F M p` for finite
   separable extensions `M / F`, and **Char-0 DVR Trace Regularity** (`dvr_trace_deRham_regular`):
   for any char-0 DVR `R` over `K` with free `Ω^1_{R/K}` and `B` an integral closure of `R` in `M`,
   `deRhamTrace K F M p (map θ)` lies in `range (deRhamMap (R → F) p)` for every `θ ∈ Ω^p_{B/K}`.
2. **Height-1 prime intersection for UFDs & Laurent rings** (`ufd_away_trace_deRham_regular`,
   `trace_twoForm_regular_laurent`, `laurentRes`): for a char-0 DVR `O_v` over `K` with rank-1
   Kähler module `Ω^1_{O_v/K} = O_v · ds` and `A = O_v[z, z⁻¹]`, every `θ ∈ Ω^2_{B/K}` (with `B`
   integral over `A` in a finite extension `M / Frac(A)`) has regular trace in `Ω^2_{A/K}`, and
   extracting `-coeff_{-1}(Tr(θ)) · ds` yields a regular 1-form in `Ω^1_{O_v/K}` vanishing on
   forms from `O_v[z]` and `O_v[z⁻¹]`.
3. **2-Open Affine Acyclicity Bridge & Infinite-Field Linear Projection**
   (`regular_residue_of_finite_P1_cover`, `exists_disjoint_line_P3`): refining any finite-cover
   Čech 1-cocycle `ω ∈ Z¹(W, Ω²)` across a 2-open affine cover `U₀, U∞` via
   `FptCechLocal.cechAugExact_of_affine` to a unique-up-to-coboundaries overlap 2-form `θ₀∞` whose
   regular Laurent trace residue in `Ω^1_{O_v/K}` is independent of choices and agrees with the
   generic-fiber residue over `L = Frac(O_v)`; plus existence of a `K`-rational line in `ℙ³`
   disjoint from any dim `≤ 1` closed subset over `κ ⊇ K`.
-/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial LaurentPolynomial nonZeroDivisors DirectSum
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace FptCech

open HodgeComputer.CechDeRham

universe u

/-! ## Part 1: Canonical Field-Trace Pushforward & Char-0 DVR Trace Regularity -/

section DeRhamTrace

variable (K F M : Type u) [CommRing K] [Field F] [Field M]
variable [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
variable [FiniteDimensional F M] [Algebra.IsSeparable F M]

/-- Canonical `F`-linear field-trace pushforward `Tr_{M/F} : Ω^p_{M/K} →ₗ[F] Ω^p_{F/K}` for a
finite separable field extension `M / F` over `K`. -/
def deRhamTrace (p : ℕ) : deRhamModule K M p →ₗ[F] deRhamModule K F p := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  let e : M ⊗[F] deRhamModule K F p ≃ₗ[F] deRhamModule K M p :=
    (deRhamModuleBaseChange K F M p).restrictScalars F
  let trTen : M ⊗[F] deRhamModule K F p →ₗ[F] F ⊗[F] deRhamModule K F p :=
    TensorProduct.map (Algebra.trace F M) LinearMap.id
  exact (TensorProduct.lid F (deRhamModule K F p)).toLinearMap.comp
    (trTen.comp e.symm.toLinearMap)

omit [FiniteDimensional F M] in
lemma deRhamTrace_smul_map (p : ℕ) (m : M) (ω : deRhamModule K F p) :
    deRhamTrace K F M p (m • deRhamMap (IsScalarTower.toAlgHom K F M) p ω) =
      Algebra.trace F M m • ω := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  have hbc : deRhamModuleBaseChange K F M p (m ⊗ₜ[F] ω) =
      m • deRhamMap (IsScalarTower.toAlgHom K F M) p ω := rfl
  rw [← hbc]
  simp only [deRhamTrace, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.restrictScalars_symm_apply, LinearEquiv.symm_apply_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]

lemma deRhamTrace_map (p : ℕ) (ω : deRhamModule K F p) :
    deRhamTrace K F M p (deRhamMap (IsScalarTower.toAlgHom K F M) p ω) =
      (Module.finrank F M : F) • ω := by
  have h1 := deRhamTrace_smul_map K F M p 1 ω
  have htr : Algebra.trace F M 1 = (Module.finrank F M : F) := by
    have h := Algebra.trace_algebraMap (R := F) (S := M) (1 : F)
    simpa [map_one, nsmul_eq_mul, mul_one] using h
  rw [one_smul, htr] at h1
  exact h1

/-- Coordinate functional `Ω^p_{M/K} →ₗ[M] M` induced by a coordinate of an `F`-basis of
`Ω^p_{F/K}` via the étale base change `M ⊗[F] Ω^p_{F/K} ≃ₗ[M] Ω^p_{M/K}`. -/
def deRhamCoordBaseChange {ι : Type*} (p : ℕ) (bF : Module.Basis ι F (deRhamModule K F p))
    (i : ι) : deRhamModule K M p →ₗ[M] M := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  let e := deRhamModuleBaseChange K F M p
  exact ((Algebra.linearMap F M).liftBaseChange M).comp
    (((bF.coord i).baseChange M).comp e.symm.toLinearMap)

omit [FiniteDimensional F M] in
lemma deRhamCoordBaseChange_smul_map {ι : Type*} (p : ℕ)
    (bF : Module.Basis ι F (deRhamModule K F p)) (i : ι) (m : M) (ω : deRhamModule K F p) :
    deRhamCoordBaseChange K F M p bF i (m • deRhamMap (IsScalarTower.toAlgHom K F M) p ω) =
      m * algebraMap F M (bF.coord i ω) := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  have hbc : deRhamModuleBaseChange K F M p (m ⊗ₜ[F] ω) =
      m • deRhamMap (IsScalarTower.toAlgHom K F M) p ω := rfl
  rw [← hbc]
  simp only [deRhamCoordBaseChange, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
    Algebra.linearMap_apply, smul_eq_mul]

omit [FiniteDimensional F M] in
lemma coord_deRhamTrace_eq_trace_coord {ι : Type*} (p : ℕ)
    (bF : Module.Basis ι F (deRhamModule K F p)) (i : ι) (ω : deRhamModule K M p) :
    bF.coord i (deRhamTrace K F M p ω) =
      Algebra.trace F M (deRhamCoordBaseChange K F M p bF i ω) := by
  have : Algebra.FormallyEtale F M := Algebra.FormallyEtale.of_isSeparable F M
  obtain ⟨t, rfl⟩ := (deRhamModuleBaseChange K F M p).surjective ω
  induction t using TensorProduct.inductionOn with
  | tmul m η =>
    change bF.coord i (deRhamTrace K F M p (m • deRhamMap (IsScalarTower.toAlgHom K F M) p η)) =
      Algebra.trace F M (deRhamCoordBaseChange K F M p bF i
        (m • deRhamMap (IsScalarTower.toAlgHom K F M) p η))
    rw [deRhamTrace_smul_map, deRhamCoordBaseChange_smul_map, map_smul, smul_eq_mul,
      mul_comm m, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

end DeRhamTrace

/-- Base-changed `F`-basis of `Ω^p_{F/K}` from an `R`-basis of `Ω^p_{R/K}` when `F = Frac(R)`. -/
def deRhamBasisFraction {K R F : Type u} [CommRing K] [CommRing R] [IsDomain R] [Field F]
    [Algebra K R] [Algebra K F] [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F]
    {ι : Type*} (p : ℕ) (bR : Module.Basis ι R (deRhamModule K R p)) :
    Module.Basis ι F (deRhamModule K F p) := by
  have : Algebra.FormallyEtale R F := Algebra.FormallyEtale.of_isLocalization (Rₘ := F) R⁰
  exact (bR.baseChange F).map (deRhamModuleBaseChange K R F p)

lemma deRhamBasisFraction_apply {K R F : Type u} [CommRing K] [CommRing R] [IsDomain R] [Field F]
    [Algebra K R] [Algebra K F] [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F]
    {ι : Type*} (p : ℕ) (bR : Module.Basis ι R (deRhamModule K R p)) (i : ι) :
    deRhamBasisFraction p bR i = deRhamMap (IsScalarTower.toAlgHom K R F) p (bR i) := by
  have : Algebra.FormallyEtale R F := Algebra.FormallyEtale.of_isLocalization (Rₘ := F) R⁰
  dsimp only [deRhamBasisFraction]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  change (1 : F) • deRhamMap (IsScalarTower.toAlgHom K R F) p (bR i) = _
  rw [one_smul]

lemma deRhamBasisFraction_coord_map {K R F : Type u} [CommRing K] [CommRing R] [IsDomain R] [Field F]
    [Algebra K R] [Algebra K F] [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F]
    {ι : Type*} (p : ℕ) (bR : Module.Basis ι R (deRhamModule K R p)) (i : ι)
    (ω : deRhamModule K R p) :
    (deRhamBasisFraction (F := F) p bR).coord i (deRhamMap (IsScalarTower.toAlgHom K R F) p ω) =
      algebraMap R F (bR.coord i ω) := by
  have hω : ω = ∑ j ∈ (bR.repr ω).support, (bR.repr ω j) • bR j := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (bR.linearCombination_repr ω).symm
  conv_lhs => rw [hω]
  rw [map_sum]
  simp_rw [deRhamMap_smul, ← deRhamBasisFraction_apply (F := F) p bR]
  rw [map_sum]
  classical
  have hterm : ∀ j, (deRhamBasisFraction (F := F) p bR).coord i
      ((IsScalarTower.toAlgHom K R F) (bR.repr ω j) • deRhamBasisFraction (F := F) p bR j) =
      if j = i then algebraMap R F (bR.repr ω j) else 0 := by
    intro j
    rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    change algebraMap R F (bR.repr ω j) * (if j = i then 1 else 0) = _
    by_cases h : j = i
    · simp only [h, ↓reduceIte, mul_one]
    · simp only [h, ↓reduceIte, mul_zero]
  refine (Finset.sum_congr rfl fun j _ => hterm j).trans ?_
  rw [Finset.sum_ite_eq']
  by_cases hi : i ∈ (bR.repr ω).support
  · simp only [hi, ↓reduceIte]; rfl
  · simp only [hi, ↓reduceIte]
    change (0 : F) = algebraMap R F (bR.repr ω i)
    rw [Finsupp.notMem_support_iff.mp hi, map_zero]

lemma mem_range_deRhamMap_iff_coord_mem {K R F : Type u} [CommRing K] [CommRing R] [IsDomain R]
    [Field F] [Algebra K R] [Algebra K F] [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F]
    {ι : Type*} (p : ℕ) (bR : Module.Basis ι R (deRhamModule K R p))
    (ω : deRhamModule K F p) :
    ω ∈ LinearMap.range (deRhamMap (IsScalarTower.toAlgHom K R F) p) ↔
      ∀ i : ι, (deRhamBasisFraction (F := F) p bR).coord i ω ∈ Set.range (algebraMap R F) := by
  constructor
  · rintro ⟨η, rfl⟩ i
    exact ⟨bR.coord i η, (deRhamBasisFraction_coord_map (F := F) p bR i η).symm⟩
  · intro h
    choose r hr using h
    let bF := deRhamBasisFraction (F := F) p bR
    refine ⟨∑ i ∈ (bF.repr ω).support, r i • bR i, ?_⟩
    rw [map_sum]
    calc ∑ i ∈ (bF.repr ω).support, deRhamMap (IsScalarTower.toAlgHom K R F) p (r i • bR i)
        = ∑ i ∈ (bF.repr ω).support, (bF.repr ω i) • bF i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [deRhamMap_smul, ← deRhamBasisFraction_apply (F := F) p bR]
          change algebraMap R F (r i) • bF i = bF.coord i ω • bF i
          rw [hr i]
      _ = ω := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using bF.linearCombination_repr ω

end FptCech


