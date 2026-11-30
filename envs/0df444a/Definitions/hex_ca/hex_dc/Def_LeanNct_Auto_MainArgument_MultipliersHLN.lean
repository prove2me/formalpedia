-- Prove2me | Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
-- name    : LeanNct_Auto_MainArgument_MultipliersHLN
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T04:04:15.631769+00:00
-- url     : https://prove2.me/theorems/cadc046a-5b00-5aed-b966-d6b242abb3cf
-- title:
--   Multipliers HLN
-- statement:
--   Definitions and structural lemmas for Multipliers HLN, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d3.hex_a0.Thm_Auto_shift_mem_A
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A
public import Theorems.hex_c5.hex_81.Thm_Auto_sqrt_sq_add_sq_mem_A

set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
noncomputable def squareRootGaussianDifference (a : ℤ → ℝ)
    (_ha : SpacedSequence a) (j : ℤ) :
    ℝ → ℝ := fun x =>
  ∫ ξ : ℝ,
    Real.sqrt (Auto.gaussian (a (j - 1) * ξ) -
      Auto.gaussian (a j * ξ)) *
      Real.cos (2 * Real.pi * x * ξ)
noncomputable def sMultiplier {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) :
    ℝ → ℝ :=
  if h : γ.orientation i = 0 then
    squareRootGaussianDifference
      (fun r => Real.sqrt ((γ.scales i 0 r) ^ 2 + (γ.scales i 1 r) ^ 2))
      (sqrt_sq_add_sq_mem_A (γ.scales_spaced i 0) (γ.scales_spaced i 1)) j
  else
    squareRootGaussianDifference
      (fun r => Real.sqrt 2 * γ.scales i 1 r)
      (smul_mem_A (γ.scales_spaced i 1) (Real.sqrt_pos.2 (by norm_num))) j
noncomputable def hMultiplier {n : ℕ} (γ : GeometricParameters n) : DoubleSequence γ.k :=
  fun i j v => sMultiplier γ i j v.1 * sMultiplier γ i j v.2 - gaussianDifference γ i j v
noncomputable def lMultiplierAtScale {n : ℕ} (γ : GeometricParameters n) (t : ℝ) :
    DoubleSequence γ.k := fun i j v =>
  ∫ p : ℝ, hMultiplier γ i j (v.1 - p, v.2 - p) * standardBumpRescale t p
def multiplierIndexSet {n : ℕ} (γ : GeometricParameters n) : Set (ℤ × ℤ) :=
  {ι | (ι.1 ≠ 0 ∧ ι.2 = 0) ∨ (ι.1 = 0 ∧ ι.2.natAbs ≤ geometricDelta γ)}
abbrev MultiplierIndex {n : ℕ} (γ : GeometricParameters n) :=
  {ι : ℤ × ℤ // ι ∈ multiplierIndexSet γ}
noncomputable def aux_multiplierIndexTruncation {n : ℕ} (γ : GeometricParameters n) (N : ℕ) :
    Finset (ℤ × ℤ) := by
  classical
  exact
    ((Finset.Icc (-(N : ℤ)) N).product (Finset.Icc (-(N : ℤ)) N)).filter
      (fun ι => ι ∈ multiplierIndexSet γ)
noncomputable def sumOverMultiplierIndex {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    (γ : GeometricParameters n) (D : MultiplierIndex γ → X) : X := by
  classical
  exact Filter.limUnder Filter.atTop fun N =>
    ∑ ι ∈ aux_multiplierIndexTruncation γ N,
      if hι : ι ∈ multiplierIndexSet γ then D ⟨ι, hι⟩ else 0
noncomputable def sumOverMultiplierIndexENNReal {n : ℕ}
    (γ : GeometricParameters n) (D : MultiplierIndex γ → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ⨆ N : ℕ, ∑ ι ∈ aux_multiplierIndexTruncation γ N,
    if hι : ι ∈ multiplierIndexSet γ then D ⟨ι, hι⟩ else 0
noncomputable def lMultiplier {n : ℕ} (γ : GeometricParameters n) (ι : MultiplierIndex γ) :
    DoubleSequence γ.k := fun i j v =>
  if _hzero : ι.1.1 = 0 then
    ∫ p : ℝ, hMultiplier γ i j (v.1 - p, v.2 - p) *
      (standardBumpRescale (γ.scales i 1 (j + ι.1.2 - 1)) p -
        standardBumpRescale (γ.scales i 1 (j + ι.1.2)) p)
  else if _hpositive : 0 < ι.1.1 then
    ∫ p : ℝ, hMultiplier γ i j (v.1 - p, v.2 - p) *
      (standardBumpRescale ((2 : ℝ) ^ (ι.1.1 - 1) *
          γ.scales i 1 (j + (geometricDelta γ : ℤ))) p -
        standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
          γ.scales i 1 (j + (geometricDelta γ : ℤ))) p)
  else
    ∫ p : ℝ, hMultiplier γ i j (v.1 - p, v.2 - p) *
      (standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
          γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) p -
        standardBumpRescale ((2 : ℝ) ^ (ι.1.1 + 1) *
          γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) p)
noncomputable def aux_fourierPlane (f : RealPlane → ℝ) (ξ : RealPlane) : ℂ :=
  ∫ v : RealPlane, (f v : ℂ) * Complex.exp
    (-((2 : ℂ) * Real.pi * Complex.I * (v.1 * ξ.1 + v.2 * ξ.2)))
noncomputable def aux_inverseFourierPlane (f : RealPlane → ℂ) (v : RealPlane) : ℂ :=
  ∫ ξ : RealPlane, f ξ * Complex.exp
    ((2 : ℂ) * Real.pi * Complex.I * (v.1 * ξ.1 + v.2 * ξ.2))
noncomputable def aux_fourierReal (f : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, (f x : ℂ) * Complex.exp (-((2 : ℂ) * Real.pi * Complex.I * x * ξ))
noncomputable def aux_fourierPlaneComplex (F : RealPlane → ℂ) (ξ : RealPlane) : ℂ :=
  ∫ v : RealPlane, F v * Complex.exp
    (-((2 : ℂ) * Real.pi * Complex.I * (v.1 * ξ.1 + v.2 * ξ.2)))
noncomputable def aux_fourierRealComplex (ρ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ p : ℝ, ρ p * Complex.exp
    (-((2 : ℂ) * Real.pi * Complex.I * (p : ℂ) * (t : ℂ)))
noncomputable def aux_diagonalShear : RealPlane ≃L[ℝ] RealPlane where
  toFun := fun v => (v.1 + v.2, v.2)
  invFun := fun v => (v.1 - v.2, v.2)
  left_inv := by
    rintro ⟨x, y⟩
    refine Prod.ext ?_ ?_
    · dsimp
      ring
    · rfl
  right_inv := by
    rintro ⟨x, y⟩
    refine Prod.ext ?_ ?_
    · dsimp
      ring
    · rfl
  map_add' := by
    rintro ⟨x, y⟩ ⟨z, w⟩
    refine Prod.ext ?_ ?_
    · dsimp
      ring
    · rfl
  map_smul' := by
    rintro c ⟨x, y⟩
    refine Prod.ext ?_ ?_
    · dsimp
      ring
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
noncomputable def aux_lMultiplierAtScale_largeScaleReorder :
    (RealPlane × ℝ) ≃L[ℝ] (RealPlane × ℝ) where
  toFun := fun p => ((p.1.1, p.2), p.1.2)
  invFun := fun p => ((p.1.1, p.2), p.1.2)
  left_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, q⟩
    rfl
  right_inv := by
    intro p
    rcases p with ⟨⟨x, q⟩, y⟩
    rfl
  map_add' := by
    intro p q
    rcases p with ⟨⟨x, y⟩, r⟩
    rcases q with ⟨⟨x', y'⟩, r'⟩
    rfl
  map_smul' := by
    intro c p
    rcases p with ⟨⟨x, y⟩, q⟩
    rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
noncomputable def aux_lMultiplierAtScale_largeScaleShear :
    (RealPlane × ℝ) ≃L[ℝ] (RealPlane × ℝ) where
  toFun := fun p => ((p.1.1, p.2), p.1.2 - p.2)
  invFun := fun p => ((p.1.1, p.2 + p.1.2), p.1.2)
  left_inv := by
    intro p
    rcases p with ⟨⟨x, y⟩, q⟩
    ext <;> dsimp; ring
  right_inv := by
    intro p
    rcases p with ⟨⟨x, q⟩, r⟩
    ext <;> dsimp; ring
  map_add' := by
    intro p q
    rcases p with ⟨⟨x, y⟩, r⟩
    rcases q with ⟨⟨x', y'⟩, r'⟩
    ext <;> dsimp; ring
  map_smul' := by
    intro c p
    rcases p with ⟨⟨x, y⟩, q⟩
    ext <;> dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
noncomputable def aux_lMultiplierNegIndices (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N : ℤ)) (-1)).image fun h => (h, 0)
noncomputable def aux_lMultiplierVerticalIndices (D : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(D : ℤ)) D).image fun l => (0, l)
noncomputable def aux_lMultiplierPosIndices (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 1 (N : ℤ)).image fun h => (h, 0)
noncomputable def aux_lMultiplierTerm {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k)
    (j : ℤ) (x : ℤ × ℤ) : RealPlane → ℝ := by
  classical
  exact if hx : x ∈ multiplierIndexSet γ then lMultiplier γ ⟨x, hx⟩ i j else 0
noncomputable def lMultiplierPartialSum {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (N : ℕ) : RealPlane → ℝ :=
  ∑ ι ∈ aux_multiplierIndexTruncation γ N, aux_lMultiplierTerm γ i j ι
noncomputable def multiplierIndexPartialSum {n : ℕ} (γ : GeometricParameters n)
    (Xι : MultiplierIndex γ → DoubleSequence γ.k) (i : Fin γ.k) (j : ℤ) (N : ℕ) :
    RealPlane → ℝ := by
  classical
  exact ∑ ξ ∈ aux_multiplierIndexTruncation γ N,
    if hξ : ξ ∈ multiplierIndexSet γ then Xι ⟨ξ, hξ⟩ i j else 0
noncomputable def sandwichMultiplierIndexPartialSum {n : ℕ} (γ : GeometricParameters n)
    (Xι : MultiplierIndex γ → DoubleSequence γ.k) (i : Fin γ.k) (j : ℤ) (N : ℕ) :
    Auto.MKernel γ.k := by
  classical
  exact ∑ ξ ∈ aux_multiplierIndexTruncation γ N,
    if hξ : ξ ∈ multiplierIndexSet γ then sandwichKernel γ (Xι ⟨ξ, hξ⟩) i j else 0
noncomputable def multiplierIndexPartialDifference {n : ℕ} (γ : GeometricParameters n)
    (X : DoubleSequence γ.k) (Xι : MultiplierIndex γ → DoubleSequence γ.k) (N : ℕ) :
    DoubleSequence γ.k := fun i j => multiplierIndexPartialSum γ Xι i j N - X i j
noncomputable def mKernelMultiplierIndexPartialSum {n : ℕ}
    (γ : GeometricParameters n)
    (Mι : MultiplierIndex γ → Auto.MKernel γ.k) (N : ℕ) :
    Auto.MKernel γ.k := by
  classical
  exact ∑ ξ ∈ aux_multiplierIndexTruncation γ N,
    if hξ : ξ ∈ multiplierIndexSet γ then Mι ⟨ξ, hξ⟩ else 0
noncomputable def prismMultiplierIndexPartialAbsoluteSum {n : ℕ}
    (γ : GeometricParameters n)
    (Mι : MultiplierIndex γ → Auto.MKernel γ.k)
    (F : Fin n → SchwartzMap (Auto.RealVector n) ℝ) (N : ℕ) :
    ℝ≥0∞ := by
  classical
  exact ∑ ξ ∈ aux_multiplierIndexTruncation γ N,
    if hξ : ξ ∈ multiplierIndexSet γ then
      ‖Auto.prismForm n γ.k γ.one_le_k γ.k_le_n
        (Mι ⟨ξ, hξ⟩) (fun i => F i)‖ₑ
    else 0
noncomputable def prismMultiplierIndexPartialSum {n : ℕ}
    (γ : GeometricParameters n)
    (Mι : MultiplierIndex γ → Auto.MKernel γ.k)
    (F : Fin n → SchwartzMap (Auto.RealVector n) ℝ) (N : ℕ) :
    ℝ := by
  classical
  exact ∑ ξ ∈ aux_multiplierIndexTruncation γ N,
    if hξ : ξ ∈ multiplierIndexSet γ then
      Auto.prismForm n γ.k γ.one_le_k γ.k_le_n
        (Mι ⟨ξ, hξ⟩) (fun i => F i)
    else 0
noncomputable def sigmaMultiplier {n : ℕ} (γ : GeometricParameters n) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) : ℝ → ℝ :=
  if hzero : ι.1.1 = 0 then
    squareRootGaussianDifference
      (fun r => γ.scales i 1 (r + ι.1.2))
      (shift_mem_A (γ.scales_spaced i 1) ι.1.2) j
  else if hpositive : 0 < ι.1.1 then
    squareRootGaussianDifference
      (fun r => (2 : ℝ) ^ ι.1.1 * γ.scales i 1 (r + (geometricDelta γ : ℤ)))
      (smul_mem_A (shift_mem_A (γ.scales_spaced i 1) (geometricDelta γ : ℤ))
        (zpow_pos (by norm_num) _)) j
  else
    squareRootGaussianDifference
      (fun r => (2 : ℝ) ^ ι.1.1 * γ.scales i 1 (r - (geometricDelta γ : ℤ)))
      (smul_mem_A (shift_mem_A (γ.scales_spaced i 1) (-(geometricDelta γ : ℤ)))
        (zpow_pos (by norm_num) _)) j
noncomputable def nMultiplierFrequency {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) : RealPlane → ℂ := fun ξ =>
  (aux_fourierReal (sigmaMultiplier γ ι i j) (ξ.1 + ξ.2))⁻¹ ^
      (if γ.k < n - 1 then 1 else 2) *
    aux_fourierPlane (lMultiplier γ ι i j) ξ
noncomputable def nMultiplierRawInverseFourier {n : ℕ} (γ : GeometricParameters n)
    (_hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) : DoubleSequence γ.k := fun i j v =>
  (aux_inverseFourierPlane (nMultiplierFrequency γ ι i j) v).re
noncomputable def nMultiplierFourScaleExponent {n : ℕ} (γ : GeometricParameters n) : ℝ :=
  if γ.k < n - 1 then -(1 / 2 : ℝ) else -1
noncomputable def nMultiplierRhoComplex {n : ℕ} (γ : GeometricParameters n)
    (_hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) : ℝ → ℂ :=
  if _hzero : ι.1.1 = 0 then
    fourScaleGaussianRho
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
      (γ.scales i 1 (j + ι.1.2 - 1)) (γ.scales i 1 (j + ι.1.2))
      (γ.scales i 1 (j + ι.1.2 - 1)) (γ.scales i 1 (j + ι.1.2))
      (nMultiplierFourScaleExponent γ)
  else if _hpositive : 0 < ι.1.1 then
    fourScaleGaussianRho
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
      ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ) - 1))
      ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
      ((2 : ℝ) ^ (ι.1.1 - 1) * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
      ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
      (nMultiplierFourScaleExponent γ)
  else
    fourScaleGaussianRho
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
      ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1))
      ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ)))
      ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1))
      ((2 : ℝ) ^ (ι.1.1 + 1) * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1))
      (nMultiplierFourScaleExponent γ)
noncomputable def nMultiplierRho {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) : ℝ → ℝ :=
  fun q => (nMultiplierRhoComplex γ hkn ι i j q).re
noncomputable def nMultiplier {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) : DoubleSequence γ.k := fun i j v =>
  ∫ q : ℝ, hMultiplier γ i j (v.1 - q, v.2 - q) * nMultiplierRho γ hkn ι i j q
end
end Auto


