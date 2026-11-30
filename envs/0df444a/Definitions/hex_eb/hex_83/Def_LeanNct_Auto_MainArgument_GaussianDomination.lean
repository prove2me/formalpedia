-- Prove2me | Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
-- name    : LeanNct_Auto_MainArgument_GaussianDomination
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T04:12:12.302307+00:00
-- url     : https://prove2.me/theorems/eb834525-7412-5976-936e-b6e9f235ebe5
-- title:
--   Gaussian Domination
-- statement:
--   Definitions and structural lemmas for Gaussian Domination, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
def aux_diagonalDerivative (f : RealPlane → ℝ) (v : RealPlane) : ℝ :=
  deriv (fun t : ℝ => f (v.1 + t, v.2 + t)) 0
def aux_natPairWeight (m : Fin 2 → ℕ) : ℕ := m 0 + m 1
def aux_gaussianDominationWeight (m : Fin 2 → ℕ) : ℝ :=
  Real.rpow 2 (-((aux_natPairWeight m : ℕ) : ℝ) / 2)
def aux_dominatingGaussianTerm (p : SequencePair) (u : Fin 2) (j : ℤ)
    (v : RealPlane) : ℝ :=
  twoDimensionalGaussian (fun r => p r j) u v
def C_hKernelEstimateGaussianDomination : ℝ :=
  4 * C_diagonalSquareRoot 2 ^ 2 + C_gaussianBumpDecay 0 2 ^ 2
def C_hKernelDerivativeEstimateGaussianDomination : ℝ :=
  4 * C_diagonalSquareRoot 2 * C_derivativeDiagonalSquareRoot 2 +
    2 * C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2
def C_gaussianDominationCombinedCard : ℕ := 36
def C_gaussianDominationCombinedDistance : ℕ := 2
def C_gaussianDominationCombined : ℝ := (2 : ℝ) ^ (153 : ℕ)
noncomputable def C_gaussDominationCase1 : ℝ :=
  2 * ((2 : ℝ) ^ (7 : ℕ) * Real.pi * Real.exp (2 * Real.pi) *
    C_standardBumpPropertiesTilde 0 2 * C_meanFourScaleGaussianKernel 2 *
    C_hKernelEstimateGaussianDomination *
    max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
      (4 * C_bumpTriangle (-(1 / 2)) (1 / 2) (3 / 2) (3 / 2) *
        C_twoBumpEstimate (3 / 2) (3 / 2)))
noncomputable def C_gaussDominationCase2 : ℝ :=
  3 * (2 : ℝ) ^ (7 : ℕ) * Real.exp (2 * Real.pi) *
    C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
    C_hKernelDerivativeEstimateGaussianDomination * C_bumpTriangle 1 1 2 2 *
    C_twoBumpEstimate 2 2
noncomputable def C_gaussDominationCase3 : ℝ :=
  (2 : ℝ) ^ (7 : ℕ) * Real.exp (2 * Real.pi) *
    C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2 *
    C_hKernelEstimateGaussianDomination * C_bumpTriangle 1 1 2 2 *
    C_twoBumpEstimate 2 2
noncomputable def aux_sMultiplierScale {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) : ℤ → ℝ :=
  if γ.orientation i = 0 then
    fun r => Real.sqrt ((γ.scales i 0 r) ^ 2 + (γ.scales i 1 r) ^ 2)
  else
    fun r => Real.sqrt 2 * γ.scales i 1 r
def aux_ValidKernelGaussianPackage {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (P : Multiset (SequencePair × Fin 2)) : Prop :=
  ∀ q ∈ P,
    q.1 0 ∈ sequenceDistanceBall (γ.scales i 1) (geometricDelta γ) ∧
      q.1 1 ∈ sequenceDistanceBall (γ.scales i 1) (geometricDelta γ)
def aux_kernelBracketProduct (q : SequencePair × Fin 2) (j : ℤ) (v : RealPlane) : ℝ :=
  scaledBracketBump 2 (q.1 0 j) (W q.2 v).1 *
    scaledBracketBump 2 (q.1 1 j) (W q.2 v).2
def aux_hKernelShiftedScale {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k)
    (m r : Fin 2) : ℤ → ℝ :=
  fun j => γ.scales i r (j + (m : ℤ) - 1)
def aux_hKernelMaxScale {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k)
    (m : Fin 2) : ℤ → ℝ :=
  fun j => max (aux_hKernelShiftedScale γ i m 0 j)
    (aux_hKernelShiftedScale γ i m 1 j)
def aux_sequencePairOf (t₀ t₁ : ℤ → ℝ) : SequencePair :=
  fun r => if r = 0 then t₀ else t₁
def aux_hKernelGaussianMultiset {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) :
    Multiset (SequencePair × Fin 2) :=
  if γ.orientation i = 0 then
    ({(aux_sequencePairOf (aux_hKernelMaxScale γ i 0)
        (aux_hKernelMaxScale γ i 0), (0 : Fin 2))} +
      {(aux_sequencePairOf (aux_hKernelMaxScale γ i 0)
        (aux_hKernelMaxScale γ i 1), (0 : Fin 2))} +
      {(aux_sequencePairOf (aux_hKernelMaxScale γ i 1)
        (aux_hKernelMaxScale γ i 0), (0 : Fin 2))} +
      {(aux_sequencePairOf (aux_hKernelMaxScale γ i 1)
        (aux_hKernelMaxScale γ i 1), (0 : Fin 2))} +
      {(aux_sequencePairOf (aux_hKernelShiftedScale γ i 0 0)
        (aux_hKernelShiftedScale γ i 0 1), (0 : Fin 2))} +
      {(aux_sequencePairOf (aux_hKernelShiftedScale γ i 1 0)
        (aux_hKernelShiftedScale γ i 1 1), (0 : Fin 2))})
  else
    ({(aux_sequencePairOf (aux_hKernelShiftedScale γ i 0 1)
        (aux_hKernelShiftedScale γ i 0 1), (0 : Fin 2))} +
      {(aux_sequencePairOf (aux_hKernelShiftedScale γ i 0 1)
        (aux_hKernelShiftedScale γ i 1 1), (0 : Fin 2))} +
      {(aux_sequencePairOf (aux_hKernelShiftedScale γ i 1 1)
        (aux_hKernelShiftedScale γ i 0 1), (0 : Fin 2))} +
      {(aux_sequencePairOf (aux_hKernelShiftedScale γ i 1 1)
        (aux_hKernelShiftedScale γ i 1 1), (0 : Fin 2))} +
      {(aux_sequencePairOf (aux_hKernelShiftedScale γ i 0 0)
        (aux_hKernelShiftedScale γ i 0 1), (1 : Fin 2))} +
      {(aux_sequencePairOf (aux_hKernelShiftedScale γ i 1 0)
        (aux_hKernelShiftedScale γ i 1 1), (1 : Fin 2))})
theorem aux_hKernelGaussianMultiset_card {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) : (aux_hKernelGaussianMultiset γ i).card = 6 := by
  classical
  by_cases h : γ.orientation i = 0 <;>
    simp [aux_hKernelGaussianMultiset, h]
def aux_HKernelGaussianBound {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (P : Multiset (SequencePair × Fin 2)) : Prop :=
  aux_ValidKernelGaussianPackage γ i P ∧ P.card = 6 ∧
    ∀ v : RealPlane, ∀ j : ℤ,
      |hMultiplier γ i j v| ≤ C_hKernelEstimateGaussianDomination *
        (P.map fun q => aux_kernelBracketProduct q j v).sum
def aux_HKernelDerivativeGaussianBound {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (P : Multiset (SequencePair × Fin 2)) : Prop :=
  aux_ValidKernelGaussianPackage γ i P ∧ P.card ≤ 6 ∧
    ∀ v : RealPlane, ∀ j : ℤ,
      |aux_diagonalDerivative (hMultiplier γ i j) v| ≤
        C_hKernelDerivativeEstimateGaussianDomination *
          (P.map fun q =>
            ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) * aux_kernelBracketProduct q j v).sum
structure aux_GaussianDominationWitness {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) (ι : MultiplierIndex γ) (C : ℝ) where
  B : Finset ℕ
  card_le : B.card ≤ C_gaussianDominationCombinedCard
  orientation : ℕ → Fin 2
  scales : ℕ → (Fin 2 → ℕ) → SequencePair
  scales_in_A : ∀ b ∈ B, ∀ m, ∀ r, SpacedSequence (scales b m r)
  distance_bound : ∀ b ∈ B, ∀ m,
    sequencePairDistance (scales b m) ≤
      (C_gaussianDominationCombinedDistance : WithTop ℕ) *
        ((geometricDelta γ + ι.1.1.natAbs + aux_natPairWeight m : ℕ) : WithTop ℕ)
  estimate : ∀ (j : ℤ) (v : RealPlane),
    |nMultiplier γ hkn ι i j v| ≤
      C * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          ∑ b ∈ B, aux_dominatingGaussianTerm (scales b m) (orientation b) j v
  series_summable : ∀ j : ℤ, ∀ v : RealPlane,
    Summable (fun m : Fin 2 → ℕ => aux_gaussianDominationWeight m *
      ∑ b ∈ B, aux_dominatingGaussianTerm (scales b m) (orientation b) j v)
  series_integrable : ∀ j : ℤ,
    Integrable (fun v : RealPlane => ∑' m : Fin 2 → ℕ,
      aux_gaussianDominationWeight m *
        ∑ b ∈ B, aux_dominatingGaussianTerm (scales b m) (orientation b) j v)
def aux_GaussianDominationConclusion {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) (ι : MultiplierIndex γ) (C : ℝ) : Prop :=
  Nonempty (aux_GaussianDominationWitness γ hkn i ι C)
def aux_caseOneExactM1Scale (q : SequencePair × Fin 2) : ℤ → ℝ :=
  if q.2 = 0 then
    fun j => (Real.sqrt 2)⁻¹ * max (q.1 0 j) (q.1 1 j)
  else q.1 1
def aux_caseOneExactSlotOf (lam : ℤ → ℝ) (q : SequencePair × Fin 2) (r : Fin 5) :
    SequencePair × Fin 2 :=
  if r = 0 then
    (aux_sequencePairOf (fun j => Real.sqrt 2 * lam j) (aux_caseOneExactM1Scale q),
      (1 : Fin 2))
  else if q.2 = 0 then
    if r = 1 then (aux_sequencePairOf (fun j => Real.sqrt 2 * q.1 0 j) lam, (0 : Fin 2))
    else if r = 2 then (aux_sequencePairOf lam (fun j => Real.sqrt 2 * q.1 1 j), (0 : Fin 2))
    else if r = 3 then (aux_sequencePairOf lam (fun j => Real.sqrt 2 * q.1 0 j), (1 : Fin 2))
    else (aux_sequencePairOf lam (fun j => Real.sqrt 2 * q.1 1 j), (1 : Fin 2))
  else
    (aux_sequencePairOf (fun j => Real.sqrt 2 * lam j) (aux_caseOneExactM1Scale q),
      (1 : Fin 2))
def aux_caseOneExactSlotTerm (lam : ℤ → ℝ) (q : SequencePair × Fin 2)
    (j : ℤ) (v : RealPlane) (r : Fin 5) : ℝ :=
  scaledBracketBumpReal (3 / 2 : ℝ) ((aux_caseOneExactSlotOf lam q r).1 0 j)
      (W (aux_caseOneExactSlotOf lam q r).2 v).1 *
    scaledBracketBumpReal (3 / 2 : ℝ) ((aux_caseOneExactSlotOf lam q r).1 1 j)
      (W (aux_caseOneExactSlotOf lam q r).2 v).2
noncomputable def caseOneOccurrence (P : Multiset (SequencePair × Fin 2))
    (k : Fin P.card) : SequencePair × Fin 2 :=
  P.toList.get (Fin.cast (Multiset.length_toList P).symm k)
def caseOneExactM1Scale (q : SequencePair × Fin 2) : ℤ → ℝ :=
  if q.2 = 0 then
    fun j => (Real.sqrt 2)⁻¹ * max (q.1 0 j) (q.1 1 j)
  else q.1 1
def caseOneExactSlotOf (lam : ℤ → ℝ) (q : SequencePair × Fin 2) (r : Fin 5) :
    SequencePair × Fin 2 :=
  if r = 0 then
    (aux_sequencePairOf (fun j => Real.sqrt 2 * lam j) (caseOneExactM1Scale q),
      (1 : Fin 2))
  else if q.2 = 0 then
    if r = 1 then (aux_sequencePairOf (fun j => Real.sqrt 2 * q.1 0 j) lam, (0 : Fin 2))
    else if r = 2 then (aux_sequencePairOf lam (fun j => Real.sqrt 2 * q.1 1 j), (0 : Fin 2))
    else if r = 3 then (aux_sequencePairOf lam (fun j => Real.sqrt 2 * q.1 0 j), (1 : Fin 2))
    else (aux_sequencePairOf lam (fun j => Real.sqrt 2 * q.1 1 j), (1 : Fin 2))
  else
    (aux_sequencePairOf (fun j => Real.sqrt 2 * lam j) (caseOneExactM1Scale q),
      (1 : Fin 2))
def caseOneLambda {n : ℕ} (γ : GeometricParameters n) (ι : MultiplierIndex γ)
    (i : Fin γ.k) : ℤ → ℝ :=
  fun j => (2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ))
def caseOneSlotIndex (b : ℕ) : Fin 6 × Fin 5 :=
  (⟨(b / 5) % 6, Nat.mod_lt _ (by norm_num)⟩,
    ⟨b % 5, Nat.mod_lt _ (by norm_num)⟩)
noncomputable def caseOneSlotNat {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (b : ℕ) : SequencePair × Fin 2 :=
  caseOneExactSlotOf (caseOneLambda γ ι i)
    (caseOneOccurrence (aux_hKernelGaussianMultiset γ i)
      (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm (caseOneSlotIndex b).1))
    (caseOneSlotIndex b).2
def caseOneB : Finset ℕ := Finset.range 30
def caseOneOrientation {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (b : ℕ) : Fin 2 :=
  (caseOneSlotNat γ ι i b).2
def caseOneScales {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (b : ℕ) (m : Fin 2 → ℕ) : SequencePair :=
  fun r j => (2 : ℝ) ^ (m r) * (caseOneSlotNat γ ι i b).1 r j
noncomputable def aux_finTwoNatEquivProd : (Fin 2 → ℕ) ≃ (ℕ × ℕ) where
  toFun := fun m => (m 0, m 1)
  invFun := fun p r => if r = 0 then p.1 else p.2
  left_inv := by
    intro m
    funext r
    fin_cases r <;> simp
  right_inv := by
    rintro ⟨a, b⟩
    rfl
def aux_caseOneSlotProduct (j : ℤ) (v : RealPlane)
    (s : SequencePair × Fin 2) : ℝ :=
  scaledBracketBumpReal (3 / 2 : ℝ) (s.1 0 j) (W s.2 v).1 *
    scaledBracketBumpReal (3 / 2 : ℝ) (s.1 1 j) (W s.2 v).2
open Filter Topology Metric
namespace aux_caseTwo
namespace ScratchCase2Fourier
end ScratchCase2Fourier
namespace ScratchCase2Witness
noncomputable def caseTwoOccurrence (P : Multiset (SequencePair × Fin 2))
    (k : Fin P.card) : SequencePair × Fin 2 :=
  P.toList.get (Fin.cast (Multiset.length_toList P).symm k)
def caseTwoMaxScale (q : SequencePair × Fin 2) : ℤ → ℝ :=
  fun j => max (q.1 0 j) (q.1 1 j)
def caseTwoLambdaMaxScale (lam : ℤ → ℝ) (q : SequencePair × Fin 2) : ℤ → ℝ :=
  fun j => max (lam j) (q.1 1 j)
def caseTwoExactSlotOf (lam : ℤ → ℝ) (q : SequencePair × Fin 2) (r : Fin 5) :
    SequencePair × Fin 2 :=
  if _hq : q.2 = 0 then
    if r = 0 then
      (aux_sequencePairOf (q.1 0) (caseTwoLambdaMaxScale lam q), (0 : Fin 2))
    else if r = 1 then
      (aux_sequencePairOf lam (caseTwoMaxScale q), (0 : Fin 2))
    else if r = 2 then
      (aux_sequencePairOf lam (caseTwoMaxScale q), (1 : Fin 2))
    else q
  else q
def caseTwoSlotIndex (b : ℕ) : Fin 6 × Fin 5 :=
  (⟨(b / 5) % 6, Nat.mod_lt _ (by norm_num)⟩,
    ⟨b % 5, Nat.mod_lt _ (by norm_num)⟩)
noncomputable def caseTwoSlotNat {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) (b : ℕ) : SequencePair × Fin 2 :=
  caseTwoExactSlotOf lam
    (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
      (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm (caseTwoSlotIndex b).1))
    (caseTwoSlotIndex b).2
def caseTwoB : Finset ℕ := Finset.range 30
def caseTwoOrientation {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) (b : ℕ) : Fin 2 :=
  (caseTwoSlotNat γ i lam b).2
def caseTwoScales {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) (b : ℕ) (m : Fin 2 → ℕ) : SequencePair :=
  fun r j => (2 : ℝ) ^ (m r) * (caseTwoSlotNat γ i lam b).1 r j
def caseTwoActiveSlots (lam : ℤ → ℝ) (q : SequencePair × Fin 2) :
    Multiset (SequencePair × Fin 2) :=
  if q.2 = 0 then
    {caseTwoExactSlotOf lam q 0} + {caseTwoExactSlotOf lam q 1} +
      {caseTwoExactSlotOf lam q 2}
  else {q}
def caseTwoActivePackage (lam : ℤ → ℝ) (P : Multiset (SequencePair × Fin 2)) :
    Multiset (SequencePair × Fin 2) :=
  P.bind (caseTwoActiveSlots lam)
end ScratchCase2Witness
namespace ScratchCase2Cohesive
open ScratchCase2Witness
noncomputable def scratch_caseTwoLambda {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) : ℤ → ℝ :=
  fun j => (2 : ℝ) ^ (ι.1.1 + 1) *
    γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)
noncomputable def scratch_caseTwoPrimitive {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) : ℝ → ℝ :=
  fun p => ∫ x : ℝ in Set.Iic p, nMultiplierRho γ hkn ι i j x
def scratch_caseTwoSlotTerm (lam : ℤ → ℝ) (q : SequencePair × Fin 2)
    (j : ℤ) (v : RealPlane) (r : Fin 5) : ℝ :=
  aux_kernelBracketProduct (ScratchCase2Witness.caseTwoExactSlotOf lam q r) j v
end ScratchCase2Cohesive
end aux_caseTwo
namespace aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable def scratch_caseThreeLambdaMinus {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) : ℤ → ℝ :=
  fun j => γ.scales i 1 (j + ι.1.2 - 1)
noncomputable def scratch_caseThreeLambdaPlus {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) : ℤ → ℝ :=
  fun j => γ.scales i 1 (j + ι.1.2)
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
def scratch_caseThreeLambda (lamMinus lamPlus : ℤ → ℝ) (e : Fin 2) : ℤ → ℝ :=
  if e = 0 then lamMinus else lamPlus
def scratch_caseThreeMaxScale (q : SequencePair × Fin 2) : ℤ → ℝ :=
  fun j => max (q.1 0 j) (q.1 1 j)
def scratch_caseThreeLambdaMaxSecondScale (lam : ℤ → ℝ) (q : SequencePair × Fin 2) :
    ℤ → ℝ :=
  fun j => max (lam j) (q.1 1 j)
def scratch_caseThreeLambdaMaxFirstScale (lam : ℤ → ℝ) (q : SequencePair × Fin 2) :
    ℤ → ℝ :=
  fun j => max (lam j) (q.1 0 j)
def scratch_caseThreeExactSlotOf (lam : ℤ → ℝ) (q : SequencePair × Fin 2) (r : Fin 3) :
    SequencePair × Fin 2 :=
  if _hq : q.2 = 0 then
    if r = 0 then
      (aux_sequencePairOf (q.1 0) (scratch_caseThreeLambdaMaxSecondScale lam q),
        (0 : Fin 2))
    else if r = 1 then
      (aux_sequencePairOf lam (scratch_caseThreeMaxScale q), (0 : Fin 2))
    else
      (aux_sequencePairOf lam (scratch_caseThreeMaxScale q), (1 : Fin 2))
  else if r = 0 then
    (aux_sequencePairOf (scratch_caseThreeLambdaMaxFirstScale lam q) (q.1 1),
      (1 : Fin 2))
  else q
def scratch_caseThreeSlotIndex (b : ℕ) : (Fin 6 × Fin 2) × Fin 3 :=
  ((⟨(b / 3 / 2) % 6, Nat.mod_lt _ (by norm_num)⟩,
    ⟨(b / 3) % 2, Nat.mod_lt _ (by norm_num)⟩),
    ⟨b % 3, Nat.mod_lt _ (by norm_num)⟩)
noncomputable def scratch_caseThreeSlotNat {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ) (b : ℕ) : SequencePair × Fin 2 :=
  scratch_caseThreeExactSlotOf
    (scratch_caseThreeLambda lamMinus lamPlus (scratch_caseThreeSlotIndex b).1.2)
    (caseTwoOccurrence (aux_hKernelGaussianMultiset γ i)
      (Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm
        (scratch_caseThreeSlotIndex b).1.1))
    (scratch_caseThreeSlotIndex b).2
def scratch_caseThreeB : Finset ℕ := Finset.range 36
noncomputable def scratch_caseThreeOrientation {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ) (b : ℕ) : Fin 2 :=
  (scratch_caseThreeSlotNat γ i lamMinus lamPlus b).2
noncomputable def scratch_caseThreeScales {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ) (b : ℕ) (m : Fin 2 → ℕ) :
    SequencePair :=
  fun r j => (2 : ℝ) ^ (m r) * (scratch_caseThreeSlotNat γ i lamMinus lamPlus b).1 r j
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable def scratch_caseThreeSlotTerm (lam : ℤ → ℝ)
    (q : SequencePair × Fin 2) (j : ℤ) (v : RealPlane) (r : Fin 3) : ℝ :=
  aux_kernelBracketProduct (scratch_caseThreeExactSlotOf lam q r) j v
end aux_caseThree
end
end Auto


