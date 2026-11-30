-- Prove2me | Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
-- name    : LeanNct_Auto_MainArgument_MainInduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:19:11.22641+00:00
-- url     : https://prove2.me/theorems/0ebb8732-501f-561b-8458-0efe9d3ddc87
-- title:
--   Main Induction
-- statement:
--   Definitions and structural lemmas for Main Induction, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_f5.hex_c8.Thm_Auto_aux_dominatingGaussianTerm_memW0
public import Theorems.hex_40.hex_ed.Thm_Auto_aux_dominatingGaussianTerm_nonneg
public import Theorems.hex_b1.hex_83.Thm_Auto_aux_eLpNorm_one_le_of_integral_norm_le
public import Theorems.hex_04.hex_60.Thm_Auto_aux_eLpNorm_one_sandwichKernel
public import Theorems.hex_f9.hex_fd.Thm_Auto_aux_gammaGaussian_nonneg
public import Theorems.hex_d6.hex_00.Thm_Auto_aux_gaussianDominationWeight_nonneg
public import Theorems.hex_e5.hex_8a.Thm_Auto_aux_gaussianDominationWeight_summable
public import Theorems.hex_77.hex_e9.Thm_Auto_aux_integral_twoDimensionalGaussian
public import Theorems.hex_cd.hex_1a.Thm_Auto_aux_lMultiplier_truncation_decomp
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_a6.hex_41.Thm_Auto_aux_summable_finTwo_product
public import Theorems.hex_d9.hex_ef.Thm_Auto_cauchySchwarzAtK_bound
public import Theorems.hex_a1.hex_03.Thm_Auto_cauchySchwarzAtNMinusOne_bound
public import Theorems.hex_2b.hex_ee.Thm_Auto_gaussianDominationCombined
public import Theorems.hex_7f.hex_40.Thm_Auto_lMultiplier_eq_nMultiplier_diagonalConvolution
public import Theorems.hex_fa.hex_6c.Thm_Auto_lMultiplier_eq_nMultiplier_diagonalConvolution_endpoint
public import Theorems.hex_95.hex_4b.Thm_Auto_nKernelWellDefinedness
public import Theorems.hex_20.hex_f8.Thm_Auto_sandwichKernel_memKernelSequence
public import Theorems.hex_d3.hex_a0.Thm_Auto_shift_mem_A
public import Theorems.hex_6d.hex_59.Thm_Auto_sigmaMultiplier_memW0
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A

set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
noncomputable def aux_sMultiplierTensorSquare {n : ℕ} (γ : GeometricParameters n) :
    DoubleSequence γ.k :=
  fun i j v => sMultiplier γ i j v.1 * sMultiplier γ i j v.2
noncomputable def aux_increaseDataKernel {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) (ι : MultiplierIndex γ) :
    KernelSequence (γ.k + 1) := fun j y =>
  (∏ m ∈ Finset.univ.filter (fun m => m < i),
      gammaGaussian γ m j (y.1 m.castSucc, y.2 m.castSucc)) *
    |nMultiplier γ hkn ι i j (y.1 i.castSucc, y.2 i.castSucc)| *
      (∏ m ∈ Finset.univ.filter (fun m => i < m),
        gammaGaussian γ m (j - 1) (y.1 m.castSucc, y.2 m.castSucc)) *
    tensorSquare (sigmaMultiplier γ ι i j) (y.1 (Fin.last γ.k), y.2 (Fin.last γ.k))
noncomputable def aux_sigmaScale {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) : ℤ → ℝ :=
  if _hzero : ι.1.1 = 0 then
    fun r => γ.scales i 1 (r + ι.1.2)
  else if _hpositive : 0 < ι.1.1 then
    fun r => (2 : ℝ) ^ ι.1.1 * γ.scales i 1 (r + (geometricDelta γ : ℤ))
  else
    fun r => (2 : ℝ) ^ ι.1.1 * γ.scales i 1 (r - (geometricDelta γ : ℤ))
theorem aux_sigmaScale_spaced {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) :
    SpacedSequence (aux_sigmaScale γ ι i) := by
  unfold aux_sigmaScale
  split_ifs with hzero hpositive
  · exact shift_mem_A (γ.scales_spaced i 1) ι.1.2
  · exact smul_mem_A (shift_mem_A (γ.scales_spaced i 1) (geometricDelta γ : ℤ))
      (zpow_pos (by norm_num) _)
  · exact smul_mem_A (shift_mem_A (γ.scales_spaced i 1) (-(geometricDelta γ : ℤ)))
      (zpow_pos (by norm_num) _)
noncomputable def aux_sigmaScalePair {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) : SequencePair :=
  fun _ r => (Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i r
theorem aux_sigmaScalePair_spaced {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (r : Fin 2) :
    SpacedSequence (aux_sigmaScalePair γ ι i r) := by
  unfold aux_sigmaScalePair
  apply smul_mem_A (aux_sigmaScale_spaced γ ι i)
  exact inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
theorem aux_sequenceDistance_common_shift_le (a b : ℤ → ℝ) (s : ℤ) :
    SequenceDistance (fun j => a (j + s)) (fun j => b (j + s)) ≤
      SequenceDistance a b := by
  classical
  by_cases hab : ∃ k : ℕ, WithinSequenceDistance a b k
  · rw [show SequenceDistance a b = (Nat.find hab : WithTop ℕ) by
      simp [SequenceDistance, hab]]
    apply aux_sequenceDistance_le_of_within
    intro j
    constructor
    · convert (Nat.find_spec hab (j + s)).1 using 1
      ring_nf
    · convert (Nat.find_spec hab (j + s)).2 using 1
      ring_nf
  · simp [SequenceDistance, hab]
theorem aux_sequenceDistance_self_lt_top (a : ℤ → ℝ) : SequenceDistance a a < ⊤ := by
  apply lt_of_le_of_lt (aux_sequenceDistance_le_of_within (a := a) (b := a) (k := 0) ?_)
    (WithTop.coe_lt_top 0)
  intro j
  simp
noncomputable def aux_augmentedIncreaseOrientation {n : ℕ} (γ : GeometricParameters n)
    {hkn : γ.k ≤ n - 1} (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C) (b : ℕ) : Fin (γ.k + 1) → Fin 2 :=
  Fin.lastCases 0 (fun r => if r = i then w.orientation b else γ.orientation r)
noncomputable def aux_augmentedIncreaseScales {n : ℕ} (γ : GeometricParameters n)
    {hkn : γ.k ≤ n - 1} (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C) (b : ℕ) (m : Fin 2 → ℕ) :
    Fin (γ.k + 1) → SequencePair :=
  Fin.lastCases (aux_sigmaScalePair γ ι i)
    (fun r => if r < i then γ.scales r else if r = i then w.scales b m
      else fun s j => γ.scales r s (j - 1))
theorem aux_augmentedIncreaseScales_spaced {n : ℕ} (γ : GeometricParameters n)
    {hkn : γ.k ≤ n - 1} (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C) (b : ℕ) (hb : b ∈ w.B)
    (m : Fin 2 → ℕ) (r : Fin (γ.k + 1)) (s : Fin 2) :
    SpacedSequence (aux_augmentedIncreaseScales γ i ι w b m r s) := by
  refine Fin.lastCases ?_ (fun q => ?_) r
  · simpa [aux_augmentedIncreaseScales] using aux_sigmaScalePair_spaced γ ι i s
  · simp only [aux_augmentedIncreaseScales, Fin.lastCases_castSucc]
    split_ifs with hlt heq
    · exact γ.scales_spaced q s
    · exact w.scales_in_A b hb m s
    · simpa only [sub_eq_add_neg] using shift_mem_A (γ.scales_spaced q s) (-1)
theorem aux_augmentedIncreaseScales_finite_distance {n : ℕ} (γ : GeometricParameters n)
    {hkn : γ.k ≤ n - 1} (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C) (b : ℕ) (hb : b ∈ w.B)
    (m : Fin 2 → ℕ) (r : Fin (γ.k + 1)) :
    SequenceDistance (aux_augmentedIncreaseScales γ i ι w b m r 0)
      (aux_augmentedIncreaseScales γ i ι w b m r 1) < ⊤ := by
  refine Fin.lastCases ?_ (fun q => ?_) r
  · simp only [aux_augmentedIncreaseScales, Fin.lastCases_last]
    change SequenceDistance (fun j => (Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i j)
      (fun j => (Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i j) < ⊤
    exact aux_sequenceDistance_self_lt_top (fun j => (Real.sqrt 2)⁻¹ * aux_sigmaScale γ ι i j)
  · simp only [aux_augmentedIncreaseScales, Fin.lastCases_castSucc]
    split_ifs with hlt heq
    · exact γ.finite_distance q
    · apply lt_of_le_of_lt (w.distance_bound b hb m)
      have htop :
          ((C_gaussianDominationCombinedDistance *
            (geometricDelta γ + ι.1.1.natAbs + aux_natPairWeight m) : ℕ) : WithTop ℕ) < ⊤ :=
        WithTop.coe_lt_top _
      simpa using htop
    · exact lt_of_le_of_lt
        (by simpa only [sub_eq_add_neg] using
          aux_sequenceDistance_common_shift_le (γ.scales q 0) (γ.scales q 1) (-1))
        (γ.finite_distance q)
noncomputable def aux_augmentedIncreaseParameters {n : ℕ} (γ : GeometricParameters n)
    {hkn : γ.k ≤ n - 1} (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C) (b : ℕ) (hb : b ∈ w.B)
    (m : Fin 2 → ℕ) : GeometricParameters n where
  k := γ.k + 1
  one_le_k := Nat.succ_le_succ (Nat.zero_le _)
  k_le_n := by
    have hn : 1 ≤ n := γ.one_le_k.trans (hkn.trans (Nat.sub_le _ _))
    calc
      γ.k + 1 ≤ (n - 1) + 1 := Nat.add_le_add_right hkn 1
      _ = n := Nat.sub_add_cancel hn
  orientation := aux_augmentedIncreaseOrientation γ i ι w b
  scales := aux_augmentedIncreaseScales γ i ι w b m
  scales_spaced := aux_augmentedIncreaseScales_spaced γ i ι w b hb m
  finite_distance := aux_augmentedIncreaseScales_finite_distance γ i ι w b hb m
noncomputable def aux_augmentedLastBaseKernel
    {n : ℕ} (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (m : Fin 2 → ℕ) (j : ℤ) : MKernel γ.k :=
  fun x => ∏ q : Fin γ.k,
    if q < i then gammaGaussian γ q j (x.1 q, x.2 q)
    else if q = i then
      aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j (x.1 q, x.2 q)
    else gammaGaussian γ q (j - 1) (x.1 q, x.2 q)
def InductPositiveTerms (n k : ℕ) (C : ℝ) (_hk : 1 ≤ k) (_hkn : k ≤ n) (_hC : 1 ≤ C) :
    Prop :=
  ∀ (γ : GeometricParameters n), γ.k = k → ∀ i : Fin γ.k,
    kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
        (sandwichKernel γ (aux_sMultiplierTensorSquare γ) i) ≤
      ENNReal.ofReal
        (C * Real.rpow (geometricDelta γ : ℝ)
          (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)))
def VanishingDiagonal (n k : ℕ) (C : ℝ) (_hk : 1 ≤ k) (_hkn : k ≤ n) (_hC : 1 ≤ C) :
    Prop :=
  ∀ (γ : GeometricParameters n), γ.k = k → ∀ i : Fin γ.k,
    kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
        (sandwichKernel γ (hMultiplier γ) i) ≤
      ENNReal.ofReal
        (C * Real.rpow (geometricDelta γ : ℝ)
          (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)))
def DiagonalBand (n k : ℕ) (C : ℝ) (_hk : 1 ≤ k) (_hkn : k ≤ n - 1) (_hC : 1 ≤ C) :
    Prop :=
  ∀ (γ : GeometricParameters n), γ.k = k → ∀ i : Fin γ.k,
    sumOverMultiplierIndexENNReal γ (fun ι =>
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
        (sandwichKernel γ (lMultiplier γ ι) i)) ≤
      ENNReal.ofReal
        (C * Real.rpow (geometricDelta γ : ℝ)
          (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)))
def IncreaseData (n k : ℕ) (C : ℝ) (_hk : 1 ≤ k) (hkn : k ≤ n - 1) (_hC : 1 ≤ C) :
    Prop :=
  ∀ (γ : GeometricParameters n) (hγ : γ.k = k) (i : Fin γ.k)
    (ι : MultiplierIndex γ),
    let hγn : γ.k ≤ n - 1 := by simpa [hγ] using hkn
    MemKernelSequence (γ.k + 1) (aux_increaseDataKernel γ hγn i ι) ∧
      kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega)
          (aux_increaseDataKernel γ hγn i ι) ≤
        ENNReal.ofReal
          (C * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
            (1 + (ι.1.1.natAbs : ℝ)) ^ 2 *
            Real.rpow (geometricDelta γ : ℝ)
              (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2)))
noncomputable def C_inductPositiveTermsImplyIncreaseData : ℝ :=
  (2 : ℝ) ^ (10 : ℕ) * C_gaussianDominationCombinedCard *
    (1 + C_gaussianDominationCombinedDistance) ^ (2 : ℕ) * C_gaussianDominationCombined
theorem aux_C_inductPositiveTermsImplyIncreaseData_pos :
    0 < C_inductPositiveTermsImplyIncreaseData := by
  unfold C_inductPositiveTermsImplyIncreaseData
    C_gaussianDominationCombinedCard C_gaussianDominationCombinedDistance
    C_gaussianDominationCombined
  positivity
theorem aux_one_le_C_inductPositiveTermsImplyIncreaseData :
    1 ≤ C_inductPositiveTermsImplyIncreaseData := by
  unfold C_inductPositiveTermsImplyIncreaseData
    C_gaussianDominationCombinedCard C_gaussianDominationCombinedDistance
    C_gaussianDominationCombined
  norm_num
namespace aux_inductPositiveTerms
noncomputable def increaseBase {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (i : Fin γ.k) (ι : MultiplierIndex γ) (j : ℤ) : MKernel γ.k :=
  fun x =>
    (∏ q ∈ Finset.univ.filter (fun q => q < i),
      gammaGaussian γ q j (x.1 q, x.2 q)) *
    |nMultiplier γ hkn ι i j (x.1 i, x.2 i)| *
    ∏ q ∈ Finset.univ.filter (fun q => i < q),
      gammaGaussian γ q (j - 1) (x.1 q, x.2 q)
noncomputable def gaussianBase {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (m : Fin 2 → ℕ) (j : ℤ) : MKernel γ.k :=
  fun x =>
    (∏ q ∈ Finset.univ.filter (fun q => q < i),
      gammaGaussian γ q j (x.1 q, x.2 q)) *
    aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j (x.1 i, x.2 i) *
    ∏ q ∈ Finset.univ.filter (fun q => i < q),
      gammaGaussian γ q (j - 1) (x.1 q, x.2 q)
noncomputable def outerGaussianProduct {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) : MKernel γ.k :=
  fun x =>
    (∏ q ∈ Finset.univ.filter (fun q => q < i),
      gammaGaussian γ q j (x.1 q, x.2 q)) *
    ∏ q ∈ Finset.univ.filter (fun q => i < q),
      gammaGaussian γ q (j - 1) (x.1 q, x.2 q)
noncomputable def finTwoNatEnum : ℕ ≃ (Fin 2 → ℕ) :=
  ((finTwoArrowEquiv ℕ).trans Nat.pairEquiv).symm
noncomputable def gaussianPartialTerm {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (c : ℝ) (N : ℕ) (j : ℤ) : MKernel γ.k :=
  fun x => c * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
    aux_gaussianDominationWeight (finTwoNatEnum N) *
    ∑ b ∈ w.B, gaussianBase γ i ι w b (finTwoNatEnum N) j x
end aux_inductPositiveTerms
noncomputable def C_betterInduction (k : ℕ) : ℝ :=
  ((2 : ℝ) ^ (15 : ℕ) * (k + 2 : ℕ) *
      Real.sqrt
        (C_gaussianDominationCombined * C_inductPositiveTermsImplyIncreaseData) +
    Real.sqrt 2) ^ (2 : ℕ)
theorem aux_one_le_C_betterInduction (k : ℕ) : 1 ≤ C_betterInduction k := by
  unfold C_betterInduction
  have hmain : 0 ≤ (2 : ℝ) ^ (15 : ℕ) * (k + 2 : ℕ) *
      Real.sqrt
        (C_gaussianDominationCombined * C_inductPositiveTermsImplyIncreaseData) := by
    positivity
  have hroot : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsum : Real.sqrt 2 ≤ (2 : ℝ) ^ (15 : ℕ) * (k + 2 : ℕ) *
      Real.sqrt
        (C_gaussianDominationCombined * C_inductPositiveTermsImplyIncreaseData) +
        Real.sqrt 2 := by
    linarith
  have hsumnonneg : 0 ≤ (2 : ℝ) ^ (15 : ℕ) * (k + 2 : ℕ) *
      Real.sqrt
        (C_gaussianDominationCombined * C_inductPositiveTermsImplyIncreaseData) +
        Real.sqrt 2 := by
    positivity
  have hsqrt : (Real.sqrt 2) ^ (2 : ℕ) = 2 := by
    rw [Real.sq_sqrt (by norm_num)]
  calc
    1 ≤ (Real.sqrt 2) ^ (2 : ℕ) := by rw [hsqrt]; norm_num
    _ ≤ ((2 : ℝ) ^ (15 : ℕ) * (k + 2 : ℕ) *
        Real.sqrt
          (C_gaussianDominationCombined * C_inductPositiveTermsImplyIncreaseData) +
        Real.sqrt 2) ^ (2 : ℕ) :=
      (sq_le_sq₀ hroot hsumnonneg).2 hsum
noncomputable def C_inductPositiveTermsTheorem : ℝ :=
  ((2 : ℝ) ^ (17 : ℕ) *
      Real.sqrt
        (C_gaussianDominationCombined * C_inductPositiveTermsImplyIncreaseData) +
    Real.sqrt 2) ^ (2 : ℕ)
theorem aux_one_le_C_inductPositiveTermsTheorem :
    1 ≤ C_inductPositiveTermsTheorem := by
  unfold C_inductPositiveTermsTheorem
  have hmain : 0 ≤ (2 : ℝ) ^ (17 : ℕ) *
      Real.sqrt
        (C_gaussianDominationCombined * C_inductPositiveTermsImplyIncreaseData) := by
    positivity
  have hroot : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsum : Real.sqrt 2 ≤ (2 : ℝ) ^ (17 : ℕ) *
      Real.sqrt
        (C_gaussianDominationCombined * C_inductPositiveTermsImplyIncreaseData) +
        Real.sqrt 2 := by
    linarith
  have hsumnonneg : 0 ≤ (2 : ℝ) ^ (17 : ℕ) *
      Real.sqrt
        (C_gaussianDominationCombined * C_inductPositiveTermsImplyIncreaseData) +
        Real.sqrt 2 := by
    positivity
  have hsqrt : (Real.sqrt 2) ^ (2 : ℕ) = 2 := by
    rw [Real.sq_sqrt (by norm_num)]
  calc
    1 ≤ (Real.sqrt 2) ^ (2 : ℕ) := by rw [hsqrt]; norm_num
    _ ≤ ((2 : ℝ) ^ (17 : ℕ) *
        Real.sqrt
          (C_gaussianDominationCombined * C_inductPositiveTermsImplyIncreaseData) +
        Real.sqrt 2) ^ (2 : ℕ) :=
      (sq_le_sq₀ hroot hsumnonneg).2 hsum
def C_vanishingDiagonalImpliesInductPositiveTerms (k : ℕ) (C : ℝ) : ℝ :=
  k * C + 2
theorem aux_one_le_C_vanishingDiagonalImpliesInductPositiveTerms (k : ℕ) {C : ℝ}
    (hC : 1 ≤ C) : 1 ≤ C_vanishingDiagonalImpliesInductPositiveTerms k C := by
  unfold C_vanishingDiagonalImpliesInductPositiveTerms
  have hnonneg : 0 ≤ (k : ℝ) * C :=
    mul_nonneg (Nat.cast_nonneg k) (by linarith)
  linarith
noncomputable def C_increaseDataImpliesDiagonalBand (k n : ℕ) (C : ℝ) : ℝ :=
  if k < n - 1 then
    (2 : ℝ) ^ (15 : ℕ) * Real.sqrt C_gaussianDominationCombined * Real.sqrt C
  else
    (2 : ℝ) ^ (10 : ℕ) * C
theorem aux_one_le_C_increaseDataImpliesDiagonalBand (k n : ℕ) {C : ℝ}
    (hC : 1 ≤ C) : 1 ≤ C_increaseDataImpliesDiagonalBand k n C := by
  unfold C_increaseDataImpliesDiagonalBand
  split_ifs
  · calc
      1 ≤ Real.sqrt C_gaussianDominationCombined * Real.sqrt C := by
        apply one_le_mul_of_one_le_of_one_le
        · rw [C_gaussianDominationCombined]
          norm_num
        · exact (Real.one_le_sqrt).2 hC
      _ ≤ (2 : ℝ) ^ (15 : ℕ) * Real.sqrt C_gaussianDominationCombined *
          Real.sqrt C := by
        nlinarith [mul_nonneg (Real.sqrt_nonneg C_gaussianDominationCombined)
          (Real.sqrt_nonneg C)]
  · calc
      1 ≤ C := hC
      _ ≤ (2 : ℝ) ^ (10 : ℕ) * C := by
        simpa using (mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) by norm_num) (by linarith : 0 ≤ C))
namespace aux_increaseDataDiagonal
mutual

theorem aux_endpoint_increase_exponent {k n : ℕ} (htop : k + 1 = n) :
    2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2) = 0 := by
  subst n
  norm_num

theorem aux_lMultiplier_seminorm_endpoint_bound {n k : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hC : 1 ≤ C)
    (hIncrease : IncreaseData n k C hk hkn hC)
    (γ : GeometricParameters n) (hγ : γ.k = k) (i : Fin γ.k)
    (ι : MultiplierIndex γ) (hend : ¬ k < n - 1) :
    kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
      (sandwichKernel γ (lMultiplier γ ι) i) ≤ ENNReal.ofReal
        (C * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
          (1 + (ι.1.1.natAbs : ℝ)) ^ 2) := by
  let hγn : γ.k ≤ n - 1 := by simpa [hγ] using hkn
  have htopK : k + 1 = n := by omega
  have htop : γ.k + 1 = n := by omega
  rcases hIncrease γ hγ i ι with ⟨_, hinc⟩
  let U : ℝ := C * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
    (1 + (ι.1.1.natAbs : ℝ)) ^ 2 *
    Real.rpow (geometricDelta γ : ℝ)
      (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2))
  have hU0 : 0 ≤ U := by
    dsimp [U]
    positivity
  have hinc' : kernelSequenceSeminorm n (γ.k + 1)
      (Nat.succ_le_succ (Nat.zero_le γ.k))
      (by omega)
      (aux_increaseDataKernel γ hγn i ι) ≤ ENNReal.ofReal U := by
    simpa [U] using hinc
  have hcore := aux_lMultiplier_seminorm_endpoint_of_increase_verified γ hγn ι i
    (by simpa [hγ] using hend) htop hU0 hinc'
  have hexp := aux_endpoint_increase_exponent htopK
  apply hcore.trans
  apply ENNReal.ofReal_le_ofReal
  dsimp [U]
  rw [hexp, Real.rpow_zero]
  simp

theorem aux_increaseData_implies_diagonalBand_endpoint {n k : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hC : 1 ≤ C)
    (hend : ¬ k < n - 1) :
    IncreaseData n k C hk hkn hC →
      DiagonalBand n k (C_increaseDataImpliesDiagonalBand k n C) hk hkn
        (aux_one_le_C_increaseDataImpliesDiagonalBand k n hC) := by
  intro hIncrease
  unfold DiagonalBand
  intro γ hγ i
  have hA : 0 ≤ C := (zero_le_one.trans hC)
  have hpoint (ι : MultiplierIndex γ) :
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
        (sandwichKernel γ (lMultiplier γ ι) i) ≤ ENNReal.ofReal
          (C * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
            (1 + (ι.1.1.natAbs : ℝ)) ^ (2 : ℕ)) := by
    convert aux_lMultiplier_seminorm_endpoint_bound hk hkn hC hIncrease γ hγ i ι hend using 1
    congr 4
    ring
  have hsum := aux_sumOverMultiplierIndex_half_le γ
    (fun ι => kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
      (sandwichKernel γ (lMultiplier γ ι) i)) C hA hpoint
  rw [C_increaseDataImpliesDiagonalBand, if_neg hend]
  let d : ℝ := geometricDelta γ
  let q : ℝ := (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)
  have htop : k + 1 = n := by omega
  have hq : q = 1 := by
    dsimp [q]
    have htopZ : (k : ℤ) + 1 = (n : ℤ) := by exact_mod_cast htop
    rw [show (k : ℤ) - (n : ℤ) + 1 = 0 by omega]
    norm_num
  have hscalar : ((2 : ℝ) ^ (10 : ℕ) * d) * C =
      (2 : ℝ) ^ (10 : ℕ) * C * Real.rpow d (2 - q) := by
    rw [hq]
    norm_num
    ring
  simpa [d, q] using hsum.trans_eq (congrArg ENNReal.ofReal hscalar)

theorem impl {n k : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hC : 1 ≤ C) :
    IncreaseData n k C hk hkn hC →
      DiagonalBand n k (C_increaseDataImpliesDiagonalBand k n C) hk hkn
        (aux_one_le_C_increaseDataImpliesDiagonalBand k n hC) := by
  by_cases hinterior : k < n - 1
  · exact aux_increaseData_implies_diagonalBand_interior hk hkn hC hinterior
  · exact aux_increaseData_implies_diagonalBand_endpoint hk hkn hC hinterior


theorem aux_scalar_test {d q A : ℝ} (hd : 0 < d) :
    ((2 : ℝ) ^ (10 : ℕ) * d) * A * Real.rpow d (1 - q) =
      (2 : ℝ) ^ (10 : ℕ) * A * Real.rpow d (2 - q) := by
  have hpow : d * Real.rpow d (1 - q) = Real.rpow d (2 - q) := by
    nth_rewrite 1 [← Real.rpow_one d]
    change Real.rpow d (1 : ℝ) * Real.rpow d (1 - q) = Real.rpow d (2 - q)
    calc
      Real.rpow d (1 : ℝ) * Real.rpow d (1 - q) =
          Real.rpow d ((1 : ℝ) + (1 - q)) :=
        (Real.rpow_add hd (1 : ℝ) (1 - q)).symm
      _ = Real.rpow d (2 - q) := by congr 1; ring
  calc
    ((2 : ℝ) ^ (10 : ℕ) * d) * A * Real.rpow d (1 - q) =
        (2 : ℝ) ^ (10 : ℕ) * A * (d * Real.rpow d (1 - q)) := by ring
    _ = _ := by rw [hpow]

theorem aux_constant_test {a b p : ℝ} :
    (2 : ℝ) ^ (10 : ℕ) * ((2 : ℝ) ^ (5 : ℕ) * a * b) * p =
      (2 : ℝ) ^ (15 : ℕ) * a * b * p := by
  have h : (2 : ℝ) ^ (15 : ℕ) = (2 : ℝ) ^ (10 : ℕ) * (2 : ℝ) ^ (5 : ℕ) := by
    rw [← pow_add]
  rw [h]
  ring

theorem aux_increaseData_implies_diagonalBand_interior {n k : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hC : 1 ≤ C)
    (hinterior : k < n - 1) :
    IncreaseData n k C hk hkn hC →
      DiagonalBand n k (C_increaseDataImpliesDiagonalBand k n C) hk hkn
        (aux_one_le_C_increaseDataImpliesDiagonalBand k n hC) := by
  intro hIncrease
  unfold DiagonalBand
  intro γ hγ i
  let d : ℝ := geometricDelta γ
  let q : ℝ := (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)
  let A : ℝ := (2 : ℝ) ^ (5 : ℕ) * Real.sqrt C_gaussianDominationCombined * Real.sqrt C
  let R : ℝ := Real.rpow d (1 - q)
  have hdpos : 0 < d := by
    dsimp [d]
    exact_mod_cast aux_one_le_geometricDelta γ
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hR : 0 ≤ R := by
    dsimp [R]
    positivity
  have hpoint (ι : MultiplierIndex γ) :
      kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
        (sandwichKernel γ (lMultiplier γ ι) i) ≤ ENNReal.ofReal
          (A * (Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 4) *
            (1 + (ι.1.1.natAbs : ℝ))) * R) := by
    have h := aux_lMultiplier_seminorm_interior_bound hk hkn hC hIncrease γ hγ i ι
      (by simpa [hγ] using hinterior)
    convert h using 1
    all_goals
      dsimp [A, R, d, q]
      ring_nf
  have hsum := aux_sumOverMultiplierIndex_quarter_le γ
    (fun ι => kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
      (sandwichKernel γ (lMultiplier γ ι) i)) A R hA hR hpoint
  rw [C_increaseDataImpliesDiagonalBand, if_pos hinterior]
  have hscalar :
      ((2 : ℝ) ^ (10 : ℕ) * d) * A * R =
        (2 : ℝ) ^ (15 : ℕ) * Real.sqrt C_gaussianDominationCombined * Real.sqrt C *
          Real.rpow d (2 - q) := by
    calc
      ((2 : ℝ) ^ (10 : ℕ) * d) * A * R =
          ((2 : ℝ) ^ (10 : ℕ) * d) * A * Real.rpow d (1 - q) := by rfl
      _ = (2 : ℝ) ^ (10 : ℕ) * A * Real.rpow d (2 - q) :=
        aux_scalar_test hdpos
      _ = (2 : ℝ) ^ (15 : ℕ) * Real.sqrt C_gaussianDominationCombined * Real.sqrt C *
          Real.rpow d (2 - q) := by
        dsimp [A]
        exact aux_constant_test
  simpa [d, q] using hsum.trans_eq (congrArg ENNReal.ofReal hscalar)


theorem aux_prismForm_transport_from_top {n k : ℕ} (hk : 1 ≤ k)
    (htop : k + 1 = n) (M : MKernel k) (F : NormalizedFunctionTuple n) :
    ∃ F0 : NormalizedFunctionTuple (k + 1),
      |prismForm n k hk (by omega) M (fun a x => F.1 a x)| =
        |prismForm (k + 1) k hk (by omega) M (fun a x => F0.1 a x)| := by
  subst n
  exact ⟨F, rfl⟩

theorem aux_prismForm_transport_to_top {n k : ℕ} (hk : 1 ≤ k)
    (htop : k + 1 = n) (M : MKernel (k + 1))
    (G : NormalizedFunctionTuple (k + 1)) :
    ∃ G' : NormalizedFunctionTuple n,
      |prismForm (k + 1) (k + 1) (by omega) le_rfl M
        (fun a x => G.1 a x)| =
      |prismForm n (k + 1) (by omega) (by omega) M
        (fun a x => G'.1 a x)| := by
  subst n
  exact ⟨G, rfl⟩

theorem aux_lMultiplier_seminorm_endpoint_of_increase_verified {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (hend : ¬ γ.k < n - 1)
    (htop : γ.k + 1 = n) {U : ℝ} (hU0 : 0 ≤ U)
    (hinc : kernelSequenceSeminorm n (γ.k + 1)
      (Nat.succ_le_succ (Nat.zero_le γ.k))
      (by omega)
      (aux_increaseDataKernel γ hkn i ι) ≤ ENNReal.ofReal U) :
    kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
      (sandwichKernel γ (lMultiplier γ ι) i) ≤ ENNReal.ofReal U := by
  classical
  unfold kernelSequenceSeminorm
  refine iSup_le fun J => ?_
  refine iSup_le fun F => ?_
  let ρ : Fin J.1 → MKernel γ.k := fun l =>
    sandwichKernel γ (nMultiplier γ hkn ι) i (l.1 : ℤ)
  let φ : Fin J.1 → ℝ → ℝ := fun l => sigmaMultiplier γ ι i (l.1 : ℤ)
  have hρ (l : Fin J.1) : MemW0 (ρ l) := by
    dsimp [ρ]
    exact sandwichKernel_memKernelSequence γ (nMultiplier γ hkn ι)
      (nKernelWellDefinedness γ hkn ι) i (l.1 : ℤ)
  have hφ (l : Fin J.1) : MemW0 (φ l) := by
    dsimp [φ]
    exact sigmaMultiplier_memW0 γ ι i (l.1 : ℤ)
  have hkernel :
      (fun y => ∑ j ∈ Finset.range J.1,
        sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y) =
        doublyCauchySchwarzKernel ρ φ i := by
    calc
      (fun y => ∑ j ∈ Finset.range J.1,
          sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y) =
          fun y => ∑ l : Fin J.1,
            sandwichKernel γ (lMultiplier γ ι) i (l.1 : ℤ) y := by
              funext y
              rw [Finset.sum_fin_eq_sum_range]
              apply Finset.sum_congr rfl
              intro j hj
              simp [Finset.mem_range.mp hj]
      _ = doublyCauchySchwarzKernel ρ φ i :=
        (aux_doublyCauchySchwarzKernel_eq_lMultiplier_partial γ hkn ι i J.1 hend).symm
  have hlift :
      (fun y => ∑ j ∈ Finset.range J.1, aux_increaseDataKernel γ hkn i ι (j : ℤ) y) =
        cauchySchwarzLift ρ φ := by
    calc
      (fun y => ∑ j ∈ Finset.range J.1,
          aux_increaseDataKernel γ hkn i ι (j : ℤ) y) =
          fun y => ∑ l : Fin J.1,
            aux_increaseDataKernel γ hkn i ι (l.1 : ℤ) y := by
              funext y
              rw [Finset.sum_fin_eq_sum_range]
              apply Finset.sum_congr rfl
              intro j hj
              simp [Finset.mem_range.mp hj]
      _ = cauchySchwarzLift ρ φ :=
        (aux_cauchySchwarzLift_eq_increaseData_partial γ hkn ι i J.1).symm
  have hnormal : min 1 (Real.rpow (J.1 : ℝ)
      (-1 + (2 : ℝ) ^ (((γ.k + 1 : ℕ) : ℤ) - (n : ℤ) + 1))) = 1 := by
    have htopz : ((γ.k + 1 : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast htop
    rw [htopz]
    norm_num
    exact_mod_cast (show 1 ≤ J.1 by omega)
  obtain ⟨F0, hF0⟩ := aux_prismForm_transport_from_top γ.one_le_k htop
    (doublyCauchySchwarzKernel ρ φ i) F
  have hsup : sSup (Set.range (fun G : NormalizedFunctionTuple (γ.k + 1) =>
      |prismForm (γ.k + 1) (γ.k + 1) (by omega) le_rfl
        (cauchySchwarzLift ρ φ) (fun a x => G.1 a x)|)) ≤ U := by
    apply csSup_le
    · exact ⟨_, ⟨F0, rfl⟩⟩
    rintro _ ⟨G, rfl⟩
    obtain ⟨G', hG'⟩ := aux_prismForm_transport_to_top γ.one_le_k htop
      (cauchySchwarzLift ρ φ) G
    change |prismForm (γ.k + 1) (γ.k + 1) (by omega) le_rfl
      (cauchySchwarzLift ρ φ) (fun a x => G.1 a x)| ≤ U
    rw [hG']
    apply (ENNReal.ofReal_le_ofReal_iff hU0).mp
    have hterm : ENNReal.ofReal
        |prismForm n (γ.k + 1) (by omega)
          (by omega)
          (cauchySchwarzLift ρ φ) (fun a x => G'.1 a x)| ≤
        kernelSequenceSeminorm n (γ.k + 1) (by omega)
          (by omega)
          (aux_increaseDataKernel γ hkn i ι) := by
          unfold kernelSequenceSeminorm
          apply le_iSup_of_le J
          apply le_iSup_of_le G'
          simpa only [hnormal, one_mul, hlift] using
            (le_refl (ENNReal.ofReal
              |prismForm n (γ.k + 1) (by omega)
                (by omega)
                (cauchySchwarzLift ρ φ) (fun a x => G'.1 a x)|))
    exact hterm.trans hinc
  have hCS :
      |prismForm n γ.k γ.one_le_k (by omega)
        (fun y => ∑ j ∈ Finset.range J.1,
          sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y)
        (fun a => F.1 a)| ≤ U := by
    calc
      |prismForm n γ.k γ.one_le_k (by omega)
          (fun y => ∑ j ∈ Finset.range J.1,
            sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y)
          (fun a => F.1 a)| =
          |prismForm n γ.k γ.one_le_k (by omega)
            (doublyCauchySchwarzKernel ρ φ i) (fun a => F.1 a)| := by rw [hkernel]
      _ = |prismForm (γ.k + 1) γ.k γ.one_le_k (by omega)
            (doublyCauchySchwarzKernel ρ φ i) (fun a => F0.1 a)| := hF0
      _ ≤ sSup (Set.range (fun G : NormalizedFunctionTuple (γ.k + 1) =>
          |prismForm (γ.k + 1) (γ.k + 1) (by omega) le_rfl
            (cauchySchwarzLift ρ φ) (fun a x => G.1 a x)|)) :=
        cauchySchwarzAtNMinusOne_bound γ.k J.1 γ.one_le_k J.2 ρ φ hρ hφ i F0.1 F0.2
      _ ≤ U := hsup
  have hnormalBottom : min 1 (Real.rpow (J.1 : ℝ)
      (-1 + (2 : ℝ) ^ ((γ.k : ℤ) - (n : ℤ) + 1))) ≤ 1 := by
    exact min_le_left _ _
  calc
    ENNReal.ofReal (min 1 (Real.rpow (J.1 : ℝ)
        (-1 + (2 : ℝ) ^ ((γ.k : ℤ) - (n : ℤ) + 1))) *
        |prismForm n γ.k γ.one_le_k γ.k_le_n
          (fun y => ∑ j ∈ Finset.range J.1,
            sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y)
          (fun a => F.1 a)|) ≤
        ENNReal.ofReal |prismForm n γ.k γ.one_le_k γ.k_le_n
          (fun y => ∑ j ∈ Finset.range J.1,
            sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y)
          (fun a => F.1 a)| := by
      apply ENNReal.ofReal_le_ofReal
      have habs : 0 ≤ |prismForm n γ.k γ.one_le_k γ.k_le_n
          (fun y => ∑ j ∈ Finset.range J.1,
            sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y)
          (fun a => F.1 a)| := abs_nonneg _
      nlinarith
    _ ≤ ENNReal.ofReal U := ENNReal.ofReal_le_ofReal hCS


theorem aux_sumOverMultiplierIndex_half_le {n : ℕ}
    (γ : GeometricParameters n) (X : MultiplierIndex γ → ℝ≥0∞)
    (A : ℝ) (hA : 0 ≤ A)
    (hpoint : ∀ ι : MultiplierIndex γ,
      X ι ≤ ENNReal.ofReal
        (A * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          (1 + (ι.1.1.natAbs : ℝ)) ^ (2 : ℕ))) :
    sumOverMultiplierIndexENNReal γ X ≤
      ENNReal.ofReal (((2 : ℝ) ^ (10 : ℕ) * (geometricDelta γ : ℝ)) * A) := by
  classical
  let D : ℕ := geometricDelta γ
  have hD : 1 ≤ D := by
    dsimp [D, geometricDelta]
    omega
  unfold sumOverMultiplierIndexENNReal
  refine iSup_le fun N => ?_
  let M : ℕ := max N (D + 1)
  have hNM : N ≤ M := by dsimp [M]; exact Nat.le_max_left _ _
  have hDM : geometricDelta γ < M := by
    dsimp [M, D]
    omega
  have hsubset := aux_truncation_mono γ hNM
  have hmem (x : ℤ × ℤ) (hx : x ∈ aux_multiplierIndexTruncation γ M) :
      x ∈ multiplierIndexSet γ :=
    aux_mem_multiplierIndex_of_truncation γ M hx
  have hsumENN :
      (∑ x ∈ aux_multiplierIndexTruncation γ N,
        if hx : x ∈ multiplierIndexSet γ then X ⟨x, hx⟩ else 0) ≤
      ENNReal.ofReal
        (∑ x ∈ aux_multiplierIndexTruncation γ M,
          A * Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
            (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ)) := by
    calc
      (∑ x ∈ aux_multiplierIndexTruncation γ N,
        if hx : x ∈ multiplierIndexSet γ then X ⟨x, hx⟩ else 0) ≤
          ∑ x ∈ aux_multiplierIndexTruncation γ M,
            if hx : x ∈ multiplierIndexSet γ then X ⟨x, hx⟩ else 0 :=
        Finset.sum_le_sum_of_subset hsubset
      _ ≤ ∑ x ∈ aux_multiplierIndexTruncation γ M,
          ENNReal.ofReal
            (A * Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
              (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ)) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [dif_pos (hmem x hx)]
        exact hpoint ⟨x, hmem x hx⟩
      _ = ENNReal.ofReal
          (∑ x ∈ aux_multiplierIndexTruncation γ M,
            A * Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
              (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ)) := by
        symm
        apply ENNReal.ofReal_sum_of_nonneg
        intro x hx
        exact mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (by norm_num) _))
          (sq_nonneg _)
  have hnv : Disjoint (aux_lMultiplierNegIndices M)
      (aux_lMultiplierVerticalIndices (geometricDelta γ)) := by
    rw [Finset.disjoint_left]
    rintro ⟨h, l⟩ hneg hvert
    simp [aux_lMultiplierNegIndices, aux_lMultiplierVerticalIndices] at hneg hvert
    omega
  have hnvpos : Disjoint
      (aux_lMultiplierNegIndices M ∪ aux_lMultiplierVerticalIndices (geometricDelta γ))
      (aux_lMultiplierPosIndices M) := by
    rw [Finset.disjoint_left]
    rintro ⟨h, l⟩ hleft hpos
    simp only [aux_lMultiplierNegIndices, Int.reduceNeg, aux_lMultiplierVerticalIndices,
      Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, ↓existsAndEq,
      true_and, exists_eq_right_right, aux_lMultiplierPosIndices] at hleft hpos
    rcases hleft with hneg | hvert <;> omega
  have hweights :
      (∑ x ∈ aux_multiplierIndexTruncation γ M,
        Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
          (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ)) ≤ (2 : ℝ) ^ (10 : ℕ) * D := by
    rw [aux_lMultiplier_truncation_decomp γ M hDM,
      Finset.sum_union hnvpos, Finset.sum_union hnv]
    have hvertical :
        (∑ x ∈ aux_lMultiplierVerticalIndices (geometricDelta γ),
          Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
            (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ)) =
          ∑ x ∈ aux_lMultiplierVerticalIndices D, (1 : ℝ) := by
      change
        (∑ x ∈ aux_lMultiplierVerticalIndices D,
          Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
            (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ)) =
          ∑ x ∈ aux_lMultiplierVerticalIndices D, (1 : ℝ)
      apply Finset.sum_congr rfl
      intro x hx
      have hx0 : x.1 = 0 := by
        unfold aux_lMultiplierVerticalIndices at hx
        rcases Finset.mem_image.mp hx with ⟨l, hl, hxl⟩
        rw [← hxl]
      rw [hx0]
      norm_num
    rw [hvertical]
    exact aux_sum_multiplier_blocks_half_le M D hD
  have hscalar :
      (∑ x ∈ aux_multiplierIndexTruncation γ M,
        A * Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
          (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ)) ≤
        ((2 : ℝ) ^ (10 : ℕ) * (D : ℝ)) * A := by
    calc
      (∑ x ∈ aux_multiplierIndexTruncation γ M,
        A * Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
          (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ)) =
          A * ∑ x ∈ aux_multiplierIndexTruncation γ M,
            Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
              (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          ring
      _ ≤ A * ((2 : ℝ) ^ (10 : ℕ) * D) :=
        mul_le_mul_of_nonneg_left hweights hA
      _ = ((2 : ℝ) ^ (10 : ℕ) * (D : ℝ)) * A := by ring
  calc
    (∑ x ∈ aux_multiplierIndexTruncation γ N,
      if hx : x ∈ multiplierIndexSet γ then X ⟨x, hx⟩ else 0) ≤
        ENNReal.ofReal
          (∑ x ∈ aux_multiplierIndexTruncation γ M,
            A * Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
              (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ)) := hsumENN
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (10 : ℕ) * (D : ℝ)) * A) :=
      ENNReal.ofReal_le_ofReal hscalar
    _ = ENNReal.ofReal (((2 : ℝ) ^ (10 : ℕ) * (geometricDelta γ : ℝ)) * A) := by
      rfl


theorem aux_sum_multiplier_blocks_half_le (N D : ℕ) (hD : 1 ≤ D) :
    (∑ x ∈ aux_lMultiplierNegIndices N,
      Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
        (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ)) +
      (∑ _x ∈ aux_lMultiplierVerticalIndices D, (1 : ℝ)) +
      ∑ x ∈ aux_lMultiplierPosIndices N,
        Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
          (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (10 : ℕ) * D := by
  have hneg := aux_sum_half_weight_neg_le N
  have hvert := aux_sum_vertical_one_le D hD
  have hpos := aux_sum_half_weight_pos_le N
  calc
    (∑ x ∈ aux_lMultiplierNegIndices N,
      Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
        (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ)) +
      (∑ x ∈ aux_lMultiplierVerticalIndices D, (1 : ℝ)) +
      ∑ x ∈ aux_lMultiplierPosIndices N,
        Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
          (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ) ≤
        (128 : ℝ) + 3 * D + 128 := by gcongr
    _ ≤ (2 : ℝ) ^ (10 : ℕ) * D := by
      have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
      nlinarith

theorem aux_truncation_mono {n : ℕ} (γ : GeometricParameters n)
    {N M : ℕ} (hNM : N ≤ M) :
    aux_multiplierIndexTruncation γ N ⊆ aux_multiplierIndexTruncation γ M := by
  rintro ⟨x1, x2⟩ hx
  simp only [aux_multiplierIndexTruncation, Finset.product_eq_sprod, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc] at hx ⊢
  rcases hx with ⟨hbox, hset⟩
  refine ⟨?_, hset⟩
  rcases hbox with ⟨⟨hx1, hx2⟩, hx3, hx4⟩
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

theorem aux_mem_multiplierIndex_of_truncation {n : ℕ}
    (γ : GeometricParameters n) (N : ℕ) {x : ℤ × ℤ}
    (hx : x ∈ aux_multiplierIndexTruncation γ N) : x ∈ multiplierIndexSet γ := by
  rcases x with ⟨x1, x2⟩
  simp only [aux_multiplierIndexTruncation, Finset.product_eq_sprod, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc] at hx
  exact hx.2

theorem aux_sumOverMultiplierIndex_quarter_le {n : ℕ}
    (γ : GeometricParameters n) (X : MultiplierIndex γ → ℝ≥0∞)
    (A R : ℝ) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hpoint : ∀ ι : MultiplierIndex γ,
      X ι ≤ ENNReal.ofReal
        (A * (Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 4) *
          (1 + (ι.1.1.natAbs : ℝ))) * R)) :
    sumOverMultiplierIndexENNReal γ X ≤
      ENNReal.ofReal (((2 : ℝ) ^ (10 : ℕ) * (geometricDelta γ : ℝ)) * A * R) := by
  classical
  let D : ℕ := geometricDelta γ
  have hD : 1 ≤ D := by
    dsimp [D, geometricDelta]
    omega
  unfold sumOverMultiplierIndexENNReal
  refine iSup_le fun N => ?_
  let M : ℕ := max N (D + 1)
  have hNM : N ≤ M := by dsimp [M]; exact Nat.le_max_left _ _
  have hDM : geometricDelta γ < M := by
    dsimp [M, D]
    omega
  have hsubset := aux_truncation_mono γ hNM
  have hmem (x : ℤ × ℤ) (hx : x ∈ aux_multiplierIndexTruncation γ M) :
      x ∈ multiplierIndexSet γ :=
    aux_mem_multiplierIndex_of_truncation γ M hx
  have hsumENN :
      (∑ x ∈ aux_multiplierIndexTruncation γ N,
        if hx : x ∈ multiplierIndexSet γ then X ⟨x, hx⟩ else 0) ≤
      ENNReal.ofReal
        (∑ x ∈ aux_multiplierIndexTruncation γ M,
          A * (Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
            (1 + (x.1.natAbs : ℝ))) * R) := by
    calc
      (∑ x ∈ aux_multiplierIndexTruncation γ N,
        if hx : x ∈ multiplierIndexSet γ then X ⟨x, hx⟩ else 0) ≤
          ∑ x ∈ aux_multiplierIndexTruncation γ M,
            if hx : x ∈ multiplierIndexSet γ then X ⟨x, hx⟩ else 0 :=
        Finset.sum_le_sum_of_subset hsubset
      _ ≤ ∑ x ∈ aux_multiplierIndexTruncation γ M,
          ENNReal.ofReal
            (A * (Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
              (1 + (x.1.natAbs : ℝ))) * R) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [dif_pos (hmem x hx)]
        exact hpoint ⟨x, hmem x hx⟩
      _ = ENNReal.ofReal
          (∑ x ∈ aux_multiplierIndexTruncation γ M,
            A * (Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
              (1 + (x.1.natAbs : ℝ))) * R) := by
        symm
        apply ENNReal.ofReal_sum_of_nonneg
        intro x hx
        exact mul_nonneg (mul_nonneg hA
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity))) hR
  have hnv : Disjoint (aux_lMultiplierNegIndices M)
      (aux_lMultiplierVerticalIndices (geometricDelta γ)) := by
    rw [Finset.disjoint_left]
    rintro ⟨h, l⟩ hneg hvert
    simp [aux_lMultiplierNegIndices, aux_lMultiplierVerticalIndices] at hneg hvert
    omega
  have hnvpos : Disjoint
      (aux_lMultiplierNegIndices M ∪ aux_lMultiplierVerticalIndices (geometricDelta γ))
      (aux_lMultiplierPosIndices M) := by
    rw [Finset.disjoint_left]
    rintro ⟨h, l⟩ hleft hpos
    simp only [aux_lMultiplierNegIndices, Int.reduceNeg, aux_lMultiplierVerticalIndices,
      Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, ↓existsAndEq,
      true_and, exists_eq_right_right, aux_lMultiplierPosIndices] at hleft hpos
    rcases hleft with hneg | hvert <;> omega
  have hweights :
      (∑ x ∈ aux_multiplierIndexTruncation γ M,
        Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
          (1 + (x.1.natAbs : ℝ))) ≤ (2 : ℝ) ^ (10 : ℕ) * D := by
    rw [aux_lMultiplier_truncation_decomp γ M hDM,
      Finset.sum_union hnvpos, Finset.sum_union hnv]
    have hvertical :
        (∑ x ∈ aux_lMultiplierVerticalIndices (geometricDelta γ),
          Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
            (1 + (x.1.natAbs : ℝ))) =
          ∑ x ∈ aux_lMultiplierVerticalIndices D, (1 : ℝ) := by
      change
        (∑ x ∈ aux_lMultiplierVerticalIndices D,
          Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
            (1 + (x.1.natAbs : ℝ))) =
          ∑ x ∈ aux_lMultiplierVerticalIndices D, (1 : ℝ)
      apply Finset.sum_congr rfl
      intro x hx
      have hx0 : x.1 = 0 := by
        unfold aux_lMultiplierVerticalIndices at hx
        rcases Finset.mem_image.mp hx with ⟨l, hl, hxl⟩
        rw [← hxl]
      rw [hx0]
      norm_num
    rw [hvertical]
    exact aux_sum_multiplier_blocks_quarter_le M D hD
  have hscalar :
      (∑ x ∈ aux_multiplierIndexTruncation γ M,
        A * (Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
          (1 + (x.1.natAbs : ℝ))) * R) ≤
        ((2 : ℝ) ^ (10 : ℕ) * (D : ℝ)) * A * R := by
    calc
      (∑ x ∈ aux_multiplierIndexTruncation γ M,
        A * (Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
          (1 + (x.1.natAbs : ℝ))) * R) =
          (A * R) *
            ∑ x ∈ aux_multiplierIndexTruncation γ M,
              Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
                (1 + (x.1.natAbs : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          ring
      _ ≤ (A * R) * ((2 : ℝ) ^ (10 : ℕ) * D) :=
        mul_le_mul_of_nonneg_left hweights (mul_nonneg hA hR)
      _ = ((2 : ℝ) ^ (10 : ℕ) * (D : ℝ)) * A * R := by ring
  calc
    (∑ x ∈ aux_multiplierIndexTruncation γ N,
      if hx : x ∈ multiplierIndexSet γ then X ⟨x, hx⟩ else 0) ≤
        ENNReal.ofReal
          (∑ x ∈ aux_multiplierIndexTruncation γ M,
            A * (Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
              (1 + (x.1.natAbs : ℝ))) * R) := hsumENN
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (10 : ℕ) * (D : ℝ)) * A * R) :=
      ENNReal.ofReal_le_ofReal hscalar
    _ = ENNReal.ofReal (((2 : ℝ) ^ (10 : ℕ) * (geometricDelta γ : ℝ)) * A * R) := by
      rfl


theorem aux_half_weight_summable :
    Summable (fun a : ℕ => Real.rpow 2 (-((a : ℝ) / 2)) * (1 + (a : ℝ)) ^ (2 : ℕ)) := by
  let q : ℝ := Real.rpow 2 (-(1 / 2 : ℝ))
  let r : ℝ := 3 / 4
  let f : ℕ → ℝ := fun a => 2 * ((↑((a + 2).choose 2) : ℝ) * r ^ a)
  have hr0 : 0 ≤ r := by dsimp [r]; norm_num
  have hrlt : ‖r‖ < 1 := by dsimp [r]; norm_num [Real.norm_eq_abs]
  have hq0 : 0 ≤ q := by
    dsimp [q]
    exact Real.rpow_nonneg (by norm_num) _
  have hqle : q ≤ r := by
    dsimp [q, r]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.sqrt_eq_rpow]
    apply (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hterm (a : ℕ) : q ^ a = Real.rpow 2 (-((a : ℝ) / 2)) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hpoly (a : ℕ) : (1 + (a : ℝ)) ^ (2 : ℕ) ≤
      2 * ((↑((a + 2).choose 2) : ℝ)) := by
    have hchoose : ((↑((a + 2).choose 2) : ℝ)) =
        ((a : ℝ) + 2) * ((a : ℝ) + 1) / 2 := by
      rw [Nat.cast_choose_two]
      push_cast
      ring
    rw [hchoose]
    have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpoint (a : ℕ) :
      Real.rpow 2 (-((a : ℝ) / 2)) * (1 + (a : ℝ)) ^ (2 : ℕ) ≤ f a := by
    rw [← hterm]
    dsimp [f]
    calc
      q ^ a * (1 + (a : ℝ)) ^ (2 : ℕ) ≤
          q ^ a * (2 * ((↑((a + 2).choose 2) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hpoly a) (pow_nonneg hq0 _)
      _ ≤ r ^ a * (2 * ((↑((a + 2).choose 2) : ℝ))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hqle _) (by positivity)
      _ = f a := by ring
  have hsumRaw := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hrlt
  have hsum : Summable f := by
    apply (hsumRaw.summable.mul_left 2).congr
    intro a
    dsimp [f]
  exact hsum.of_nonneg_of_le (fun a =>
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _)) hpoint

theorem aux_half_weight_tsum_le_oneTwentyEight :
    (∑' a : ℕ, Real.rpow 2 (-((a : ℝ) / 2)) * (1 + (a : ℝ)) ^ (2 : ℕ)) ≤
      (128 : ℝ) := by
  let q : ℝ := Real.rpow 2 (-(1 / 2 : ℝ))
  let r : ℝ := 3 / 4
  let f : ℕ → ℝ := fun a => 2 * ((↑((a + 2).choose 2) : ℝ) * r ^ a)
  have hr0 : 0 ≤ r := by dsimp [r]; norm_num
  have hrlt : ‖r‖ < 1 := by dsimp [r]; norm_num [Real.norm_eq_abs]
  have hq0 : 0 ≤ q := by
    dsimp [q]
    exact Real.rpow_nonneg (by norm_num) _
  have hqle : q ≤ r := by
    dsimp [q, r]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.sqrt_eq_rpow]
    apply (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hterm (a : ℕ) : q ^ a = Real.rpow 2 (-((a : ℝ) / 2)) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hpoly (a : ℕ) : (1 + (a : ℝ)) ^ (2 : ℕ) ≤
      2 * ((↑((a + 2).choose 2) : ℝ)) := by
    have hchoose : ((↑((a + 2).choose 2) : ℝ)) =
        ((a : ℝ) + 2) * ((a : ℝ) + 1) / 2 := by
      rw [Nat.cast_choose_two]
      push_cast
      ring
    rw [hchoose]
    have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpoint (a : ℕ) :
      Real.rpow 2 (-((a : ℝ) / 2)) * (1 + (a : ℝ)) ^ (2 : ℕ) ≤ f a := by
    rw [← hterm]
    dsimp [f]
    calc
      q ^ a * (1 + (a : ℝ)) ^ (2 : ℕ) ≤
          q ^ a * (2 * ((↑((a + 2).choose 2) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hpoly a) (pow_nonneg hq0 _)
      _ ≤ r ^ a * (2 * ((↑((a + 2).choose 2) : ℝ))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hqle _) (by positivity)
      _ = f a := by ring
  have hsumRaw := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hrlt
  have hsum : Summable f := by
    apply (hsumRaw.summable.mul_left 2).congr
    intro a
    dsimp [f]
  have hweight : Summable (fun a : ℕ =>
      Real.rpow 2 (-((a : ℝ) / 2)) * (1 + (a : ℝ)) ^ (2 : ℕ)) :=
    hsum.of_nonneg_of_le (fun a =>
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _)) hpoint
  have hftsum : (∑' a : ℕ, f a) = (128 : ℝ) := by
    calc
      (∑' a : ℕ, f a) = 2 * ∑' a : ℕ, ((↑((a + 2).choose 2) : ℝ) * r ^ a) := by
        rw [tsum_mul_left]
      _ = 2 * (1 / (1 - r) ^ (2 + 1)) := by rw [hsumRaw.tsum_eq]
      _ = (128 : ℝ) := by dsimp [r]; norm_num
  calc
    (∑' a : ℕ, Real.rpow 2 (-((a : ℝ) / 2)) * (1 + (a : ℝ)) ^ (2 : ℕ)) ≤
        ∑' a : ℕ, f a :=
      Summable.tsum_le_tsum hpoint hweight hsum
    _ = (128 : ℝ) := hftsum

theorem aux_sum_half_weight_pos_le (N : ℕ) :
    (∑ x ∈ aux_lMultiplierPosIndices N,
      Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
        (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ)) ≤ (128 : ℝ) := by
  classical
  let w : ℕ → ℝ := fun a => Real.rpow 2 (-((a : ℝ) / 2)) * (1 + (a : ℝ)) ^ (2 : ℕ)
  have hw0 (a : ℕ) : 0 ≤ w a := by dsimp [w]; positivity
  have hwsum : Summable w := by simpa [w] using aux_half_weight_summable
  have hwtail : (∑' a : ℕ, w a) ≤ (128 : ℝ) := by
    simpa [w] using aux_half_weight_tsum_le_oneTwentyEight
  let s : Finset ℤ := Finset.Icc 1 (N : ℤ)
  have hnonneg {z : ℤ} (hz : z ∈ s) : 0 ≤ z := by
    dsimp only [s] at hz
    rw [Finset.mem_Icc] at hz
    omega
  have hinj : Set.InjOn Int.natAbs (↑s : Set ℤ) := by
    intro x hx y hy hxy
    have hcast : (x.natAbs : ℤ) = (y.natAbs : ℤ) := congrArg Int.ofNat hxy
    rw [Int.natAbs_of_nonneg (hnonneg hx), Int.natAbs_of_nonneg (hnonneg hy)] at hcast
    exact hcast
  have hsum : (∑ z ∈ s, w z.natAbs) ≤ (128 : ℝ) := by
    calc
      (∑ z ∈ s, w z.natAbs) = ∑ a ∈ s.image Int.natAbs, w a := by
        symm
        exact Finset.sum_image hinj
      _ ≤ ∑' a : ℕ, w a := hwsum.sum_le_tsum _ (fun a ha => hw0 a)
      _ ≤ 128 := hwtail
  unfold aux_lMultiplierPosIndices
  rw [Finset.sum_image]
  · convert hsum using 1
    apply Finset.sum_congr rfl
    intro z hz
    dsimp [s, w]
    congr 1
    ring_nf
  · intro a ha b hb hab
    exact congrArg Prod.fst hab

theorem aux_sum_half_weight_neg_le (N : ℕ) :
    (∑ x ∈ aux_lMultiplierNegIndices N,
      Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 2) *
        (1 + (x.1.natAbs : ℝ)) ^ (2 : ℕ)) ≤ (128 : ℝ) := by
  classical
  let w : ℕ → ℝ := fun a => Real.rpow 2 (-((a : ℝ) / 2)) * (1 + (a : ℝ)) ^ (2 : ℕ)
  have hw0 (a : ℕ) : 0 ≤ w a := by dsimp [w]; positivity
  have hwsum : Summable w := by simpa [w] using aux_half_weight_summable
  have hwtail : (∑' a : ℕ, w a) ≤ (128 : ℝ) := by
    simpa [w] using aux_half_weight_tsum_le_oneTwentyEight
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) (-1)
  have hnonpos {z : ℤ} (hz : z ∈ s) : z ≤ 0 := by
    dsimp only [s] at hz
    rw [Finset.mem_Icc] at hz
    omega
  have hinj : Set.InjOn Int.natAbs (↑s : Set ℤ) := by
    intro x hx y hy hxy
    have hcast : (x.natAbs : ℤ) = (y.natAbs : ℤ) := congrArg Int.ofNat hxy
    rw [Int.ofNat_natAbs_of_nonpos (hnonpos hx),
      Int.ofNat_natAbs_of_nonpos (hnonpos hy)] at hcast
    omega
  have hsum : (∑ z ∈ s, w z.natAbs) ≤ (128 : ℝ) := by
    calc
      (∑ z ∈ s, w z.natAbs) = ∑ a ∈ s.image Int.natAbs, w a := by
        symm
        exact Finset.sum_image hinj
      _ ≤ ∑' a : ℕ, w a := hwsum.sum_le_tsum _ (fun a ha => hw0 a)
      _ ≤ 128 := hwtail
  unfold aux_lMultiplierNegIndices
  rw [Finset.sum_image]
  · convert hsum using 1
    apply Finset.sum_congr rfl
    intro z hz
    dsimp [s, w]
    congr 1
    ring_nf
  · intro a ha b hb hab
    exact congrArg Prod.fst hab


theorem aux_quarter_weight_summable :
    Summable (fun a : ℕ => Real.rpow 2 (-((a : ℝ) / 4)) * (1 + (a : ℝ))) := by
  let q : ℝ := Real.rpow 2 (-(1 / 4 : ℝ))
  let r : ℝ := 6 / 7
  let f : ℕ → ℝ := fun a => ((a : ℝ) + 1) * r ^ a
  have hr0 : 0 ≤ r := by dsimp [r]; norm_num
  have hrlt : ‖r‖ < 1 := by dsimp [r]; norm_num [Real.norm_eq_abs]
  have hq0 : 0 ≤ q := by
    dsimp [q]
    exact Real.rpow_nonneg (by norm_num) _
  have hqpow : q ^ 4 = (1 / 2 : ℝ) := by
    dsimp [q]
    calc
      (Real.rpow 2 (-(1 / 4 : ℝ))) ^ 4 =
          Real.rpow 2 (-(1 / 4 : ℝ) * (4 : ℝ)) :=
        (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 4 : ℝ)) 4).symm
      _ = Real.rpow 2 (-1 : ℝ) := by congr 1; ring
      _ = (1 / 2 : ℝ) := by
        change (2 : ℝ) ^ (-(1 : ℝ)) = _
        rw [Real.rpow_neg_one]
        norm_num
  have hqle : q ≤ r := by
    by_contra h
    have hlt : r < q := lt_of_not_ge h
    have hpow : r ^ 4 < q ^ 4 :=
      pow_lt_pow_left₀ hlt hr0 (by norm_num)
    rw [hqpow] at hpow
    dsimp [r] at hpow
    norm_num at hpow
  have hterm (a : ℕ) : q ^ a = Real.rpow 2 (-((a : ℝ) / 4)) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hpoint (a : ℕ) :
      Real.rpow 2 (-((a : ℝ) / 4)) * (1 + (a : ℝ)) ≤ f a := by
    rw [← hterm]
    dsimp [f]
    nlinarith [pow_nonneg hr0 a, pow_le_pow_left₀ hq0 hqle a]
  have hsumRaw := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hrlt
  have hsum : Summable f := by
    apply hsumRaw.summable.congr
    intro a
    dsimp [f]
    simp [Nat.choose_one_right]
  exact hsum.of_nonneg_of_le (fun a =>
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity)) hpoint

theorem aux_quarter_weight_tsum_le_fortyNine :
    (∑' a : ℕ, Real.rpow 2 (-((a : ℝ) / 4)) * (1 + (a : ℝ))) ≤ (49 : ℝ) := by
  let q : ℝ := Real.rpow 2 (-(1 / 4 : ℝ))
  let r : ℝ := 6 / 7
  let f : ℕ → ℝ := fun a => ((a : ℝ) + 1) * r ^ a
  have hr0 : 0 ≤ r := by dsimp [r]; norm_num
  have hrlt : ‖r‖ < 1 := by dsimp [r]; norm_num [Real.norm_eq_abs]
  have hq0 : 0 ≤ q := by
    dsimp [q]
    exact Real.rpow_nonneg (by norm_num) _
  have hqpow : q ^ 4 = (1 / 2 : ℝ) := by
    dsimp [q]
    calc
      (Real.rpow 2 (-(1 / 4 : ℝ))) ^ 4 =
          Real.rpow 2 (-(1 / 4 : ℝ) * (4 : ℝ)) :=
        (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 4 : ℝ)) 4).symm
      _ = Real.rpow 2 (-1 : ℝ) := by congr 1; ring
      _ = (1 / 2 : ℝ) := by
        change (2 : ℝ) ^ (-(1 : ℝ)) = _
        rw [Real.rpow_neg_one]
        norm_num
  have hqle : q ≤ r := by
    by_contra h
    have hlt : r < q := lt_of_not_ge h
    have hpow : r ^ 4 < q ^ 4 :=
      pow_lt_pow_left₀ hlt hr0 (by norm_num)
    rw [hqpow] at hpow
    dsimp [r] at hpow
    norm_num at hpow
  have hterm (a : ℕ) : q ^ a = Real.rpow 2 (-((a : ℝ) / 4)) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hpoint (a : ℕ) :
      Real.rpow 2 (-((a : ℝ) / 4)) * (1 + (a : ℝ)) ≤ f a := by
    rw [← hterm]
    dsimp [f]
    nlinarith [pow_nonneg hr0 a, pow_le_pow_left₀ hq0 hqle a]
  have hsumRaw := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hrlt
  have hsum : Summable f := by
    apply hsumRaw.summable.congr
    intro a
    dsimp [f]
    simp [Nat.choose_one_right]
  have hweight : Summable (fun a : ℕ =>
      Real.rpow 2 (-((a : ℝ) / 4)) * (1 + (a : ℝ))) :=
    hsum.of_nonneg_of_le (fun a =>
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity)) hpoint
  have hftsum : (∑' a : ℕ, f a) = (49 : ℝ) := by
    calc
      (∑' a : ℕ, f a) =
          ∑' a : ℕ, ((↑((a + 1).choose 1) : ℝ) * r ^ a) := by
            apply tsum_congr
            intro a
            dsimp [f]
            simp [Nat.choose_one_right]
      _ = 1 / (1 - r) ^ (1 + 1) := hsumRaw.tsum_eq
      _ = (49 : ℝ) := by dsimp [r]; norm_num
  calc
    (∑' a : ℕ, Real.rpow 2 (-((a : ℝ) / 4)) * (1 + (a : ℝ))) ≤
        ∑' a : ℕ, f a :=
      Summable.tsum_le_tsum hpoint hweight hsum
    _ = (49 : ℝ) := hftsum

theorem aux_sum_quarter_weight_pos_le (N : ℕ) :
    (∑ x ∈ aux_lMultiplierPosIndices N,
      Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
        (1 + (x.1.natAbs : ℝ))) ≤ (49 : ℝ) := by
  classical
  let w : ℕ → ℝ := fun a => Real.rpow 2 (-((a : ℝ) / 4)) * (1 + (a : ℝ))
  have hw0 (a : ℕ) : 0 ≤ w a := by
    dsimp [w]
    positivity
  have hwsum : Summable w := by
    simpa [w] using aux_quarter_weight_summable
  have hwtail : (∑' a : ℕ, w a) ≤ (49 : ℝ) := by
    simpa [w] using aux_quarter_weight_tsum_le_fortyNine
  let s : Finset ℤ := Finset.Icc 1 (N : ℤ)
  have hnonneg {z : ℤ} (hz : z ∈ s) : 0 ≤ z := by
    dsimp only [s] at hz
    rw [Finset.mem_Icc] at hz
    omega
  have hinj : Set.InjOn Int.natAbs (↑s : Set ℤ) := by
    intro x hx y hy hxy
    have hcast : (x.natAbs : ℤ) = (y.natAbs : ℤ) := congrArg Int.ofNat hxy
    rw [Int.natAbs_of_nonneg (hnonneg hx),
      Int.natAbs_of_nonneg (hnonneg hy)] at hcast
    exact hcast
  have hsum : (∑ z ∈ s, w z.natAbs) ≤ (49 : ℝ) := by
    calc
      (∑ z ∈ s, w z.natAbs) = ∑ a ∈ s.image Int.natAbs, w a := by
        symm
        exact Finset.sum_image hinj
      _ ≤ ∑' a : ℕ, w a := hwsum.sum_le_tsum _ (fun a ha => hw0 a)
      _ ≤ 49 := hwtail
  unfold aux_lMultiplierPosIndices
  rw [Finset.sum_image]
  · convert hsum using 1
    apply Finset.sum_congr rfl
    intro z hz
    dsimp [s, w]
    congr 1
    ring_nf
  · intro a ha b hb hab
    exact congrArg Prod.fst hab

theorem aux_sum_quarter_weight_neg_le (N : ℕ) :
    (∑ x ∈ aux_lMultiplierNegIndices N,
      Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
        (1 + (x.1.natAbs : ℝ))) ≤ (49 : ℝ) := by
  classical
  let w : ℕ → ℝ := fun a => Real.rpow 2 (-((a : ℝ) / 4)) * (1 + (a : ℝ))
  have hw0 (a : ℕ) : 0 ≤ w a := by
    dsimp [w]
    positivity
  have hwsum : Summable w := by
    simpa [w] using aux_quarter_weight_summable
  have hwtail : (∑' a : ℕ, w a) ≤ (49 : ℝ) := by
    simpa [w] using aux_quarter_weight_tsum_le_fortyNine
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) (-1)
  have hnonpos {z : ℤ} (hz : z ∈ s) : z ≤ 0 := by
    dsimp only [s] at hz
    rw [Finset.mem_Icc] at hz
    omega
  have hinj : Set.InjOn Int.natAbs (↑s : Set ℤ) := by
    intro x hx y hy hxy
    have hcast : (x.natAbs : ℤ) = (y.natAbs : ℤ) := congrArg Int.ofNat hxy
    rw [Int.ofNat_natAbs_of_nonpos (hnonpos hx),
      Int.ofNat_natAbs_of_nonpos (hnonpos hy)] at hcast
    omega
  have hsum : (∑ z ∈ s, w z.natAbs) ≤ (49 : ℝ) := by
    calc
      (∑ z ∈ s, w z.natAbs) = ∑ a ∈ s.image Int.natAbs, w a := by
        symm
        exact Finset.sum_image hinj
      _ ≤ ∑' a : ℕ, w a := hwsum.sum_le_tsum _ (fun a ha => hw0 a)
      _ ≤ 49 := hwtail
  unfold aux_lMultiplierNegIndices
  rw [Finset.sum_image]
  · convert hsum using 1
    apply Finset.sum_congr rfl
    intro z hz
    dsimp [s, w]
    congr 1
    ring_nf
  · intro a ha b hb hab
    exact congrArg Prod.fst hab

theorem aux_sum_vertical_one_le (D : ℕ) (hD : 1 ≤ D) :
    (∑ _x ∈ aux_lMultiplierVerticalIndices D, (1 : ℝ)) ≤ 3 * D := by
  classical
  unfold aux_lMultiplierVerticalIndices
  rw [Finset.sum_image]
  · rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
    norm_cast
    omega
  · intro a ha b hb hab
    exact congrArg Prod.snd hab

theorem aux_sum_multiplier_blocks_quarter_le (N D : ℕ) (hD : 1 ≤ D) :
    (∑ x ∈ aux_lMultiplierNegIndices N,
      Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
        (1 + (x.1.natAbs : ℝ))) +
      (∑ _x ∈ aux_lMultiplierVerticalIndices D, (1 : ℝ)) +
      ∑ x ∈ aux_lMultiplierPosIndices N,
        Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
          (1 + (x.1.natAbs : ℝ)) ≤ (2 : ℝ) ^ (10 : ℕ) * D := by
  have hneg := aux_sum_quarter_weight_neg_le N
  have hvert := aux_sum_vertical_one_le D hD
  have hpos := aux_sum_quarter_weight_pos_le N
  calc
    (∑ x ∈ aux_lMultiplierNegIndices N,
      Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
        (1 + (x.1.natAbs : ℝ))) +
      (∑ x ∈ aux_lMultiplierVerticalIndices D, (1 : ℝ)) +
      ∑ x ∈ aux_lMultiplierPosIndices N,
        Real.rpow 2 (-((x.1.natAbs : ℕ) : ℝ) / 4) *
          (1 + (x.1.natAbs : ℝ)) ≤
        (49 : ℝ) + 3 * D + 49 := by gcongr
    _ ≤ (2 : ℝ) ^ (10 : ℕ) * D := by
      have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
      nlinarith


theorem aux_lMultiplier_seminorm_interior_bound {n k : ℕ} {C : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) (hC : 1 ≤ C)
    (hIncrease : IncreaseData n k C hk hkn hC)
    (γ : GeometricParameters n) (hγ : γ.k = k) (i : Fin γ.k)
    (ι : MultiplierIndex γ) (hinterior : γ.k < n - 1) :
    kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
      (sandwichKernel γ (lMultiplier γ ι) i) ≤ ENNReal.ofReal
        ((2 : ℝ) ^ (5 : ℕ) * Real.sqrt C_gaussianDominationCombined * Real.sqrt C *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 4) *
          (1 + (ι.1.1.natAbs : ℝ)) *
          Real.rpow (geometricDelta γ : ℝ)
            (1 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1))) := by
  let hγn : γ.k ≤ n - 1 := by simpa [hγ] using hkn
  rcases hIncrease γ hγ i ι with ⟨_, hinc⟩
  let h : ℝ := (ι.1.1.natAbs : ℝ)
  let d : ℝ := geometricDelta γ
  let q : ℝ := (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)
  let U : ℝ := C * Real.rpow 2 (-(h / 2)) * (1 + h) ^ (2 : ℕ) *
    Real.rpow d (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2))
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hd0 : 0 ≤ d := by
    dsimp [d]
    positivity
  have hh0 : 0 ≤ h := by
    dsimp [h]
    exact Nat.cast_nonneg _
  have hU0 : 0 ≤ U := by
    dsimp [U]
    positivity
  have hpow : (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2) = 2 * q := by
    dsimp [q]
    have hshift : (k : ℤ) - (n : ℤ) + 2 =
        ((k : ℤ) - (n : ℤ) + 1) + 1 := by ring
    rw [hshift, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hinc' : kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega)
      (aux_increaseDataKernel γ hγn i ι) ≤ ENNReal.ofReal U := by
    simpa [U, h, d] using hinc
  have hcore := aux_lMultiplier_seminorm_interior_of_increase γ hγn ι i hinterior
    hU0 hinc'
  have hsqrtU : Real.sqrt U =
      Real.sqrt C * Real.rpow 2 (-h / 4) * (1 + h) *
        Real.rpow d (1 - q) := by
    simpa [U, hpow, neg_div] using aux_sqrt_increase_product hC0 hd0 hh0
      (C := C) (d := d) (h := h) (q := q)
  have hright0 : 0 ≤ Real.sqrt C * Real.rpow 2 (-h / 4) * (1 + h) *
      Real.rpow d (1 - q) := by
    apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · exact Real.sqrt_nonneg _
        · exact Real.rpow_nonneg (by norm_num) _
      · linarith
    · exact Real.rpow_nonneg hd0 _
  apply hcore.trans
  apply ENNReal.ofReal_le_ofReal
  rw [hsqrtU]
  calc
    Real.sqrt ((2 : ℝ) ^ (9 : ℕ) * C_gaussianDominationCombined) *
        (Real.sqrt C * Real.rpow 2 (-h / 4) * (1 + h) * Real.rpow d (1 - q)) ≤
        ((2 : ℝ) ^ (5 : ℕ) * Real.sqrt C_gaussianDominationCombined) *
          (Real.sqrt C * Real.rpow 2 (-h / 4) * (1 + h) * Real.rpow d (1 - q)) :=
      mul_le_mul_of_nonneg_right aux_sqrt_gaussianDomination_le_two_pow_five
        hright0
    _ = (2 : ℝ) ^ (5 : ℕ) * Real.sqrt C_gaussianDominationCombined * Real.sqrt C *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 4) *
        (1 + (ι.1.1.natAbs : ℝ)) *
        Real.rpow (geometricDelta γ : ℝ)
          (1 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)) := by
      dsimp [h, d, q]
      ring

theorem aux_one_le_geometricDelta {n : ℕ} (γ : GeometricParameters n) :
    1 ≤ geometricDelta γ := by
  unfold geometricDelta
  omega


theorem aux_sqrt_increase_product {C d h q : ℝ}
    (hC0 : 0 ≤ C) (hd0 : 0 ≤ d) (hh0 : 0 ≤ h) :
    Real.sqrt (C * Real.rpow 2 (-h / 2) * (1 + h) ^ (2 : ℕ) *
      Real.rpow d (2 - 2 * q)) =
      Real.sqrt C * Real.rpow 2 (-h / 4) * (1 + h) *
        Real.rpow d (1 - q) := by
  let X : ℝ := C * Real.rpow 2 (-h / 2) * (1 + h) ^ (2 : ℕ) *
    Real.rpow d (2 - 2 * q)
  let Y : ℝ := Real.sqrt C * Real.rpow 2 (-h / 4) * (1 + h) *
    Real.rpow d (1 - q)
  have hX0 : 0 ≤ X := by
    dsimp [X]
    positivity
  have hY0 : 0 ≤ Y := by
    dsimp [Y]
    positivity
  have htwo : (Real.rpow 2 (-h / 4)) ^ 2 = Real.rpow 2 (-h / 2) := by
    calc
      (Real.rpow 2 (-h / 4)) ^ 2 = Real.rpow 2 ((-h / 4) * (2 : ℝ)) :=
        (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-h / 4) 2).symm
      _ = Real.rpow 2 (-h / 2) := by congr 1; ring
  have hdPow : (Real.rpow d (1 - q)) ^ 2 = Real.rpow d (2 - 2 * q) := by
    calc
      (Real.rpow d (1 - q)) ^ 2 = Real.rpow d ((1 - q) * (2 : ℝ)) :=
        (Real.rpow_mul_natCast hd0 (1 - q) 2).symm
      _ = Real.rpow d (2 - 2 * q) := by congr 1; ring
  have hsq : Y ^ 2 = X := by
    dsimp [X, Y]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC0]
    change C * (Real.rpow 2 (-h / 4)) ^ 2 * (1 + h) ^ 2 *
        (Real.rpow d (1 - q)) ^ 2 =
      C * Real.rpow 2 (-h / 2) * (1 + h) ^ 2 * Real.rpow d (2 - 2 * q)
    rw [htwo, hdPow]
  have hsqrt0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  have hsquare : (Real.sqrt X) ^ 2 = Y ^ 2 := by
    rw [Real.sq_sqrt hX0, hsq]
  have hEq : Real.sqrt X = Y := by nlinarith
  simpa [X, Y] using hEq

theorem aux_sqrt_gaussianDomination_le_two_pow_five :
    Real.sqrt ((2 : ℝ) ^ (9 : ℕ) * C_gaussianDominationCombined) ≤
      (2 : ℝ) ^ (5 : ℕ) * Real.sqrt C_gaussianDominationCombined := by
  have hC0 : 0 ≤ C_gaussianDominationCombined := by
    unfold C_gaussianDominationCombined
    positivity
  have hX0 : 0 ≤ Real.sqrt ((2 : ℝ) ^ (9 : ℕ) * C_gaussianDominationCombined) :=
    Real.sqrt_nonneg _
  have hY0 : 0 ≤ (2 : ℝ) ^ (5 : ℕ) * Real.sqrt C_gaussianDominationCombined := by
    positivity
  have hsq : (Real.sqrt ((2 : ℝ) ^ (9 : ℕ) * C_gaussianDominationCombined)) ^ 2 ≤
      ((2 : ℝ) ^ (5 : ℕ) * Real.sqrt C_gaussianDominationCombined) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hC0]
    nlinarith
  nlinarith


theorem aux_normalized_cauchy_real {J : ℕ} {a a' P S D U : ℝ}
    (ha : 0 ≤ a) (hP0 : 0 ≤ P) (hS0 : 0 ≤ S) (hD0 : 0 ≤ D) (hU0 : 0 ≤ U)
    (hsquare : a ^ 2 * (J : ℝ) = a')
    (hP : a' * P ≤ U) (hS : S ≤ D * (J : ℝ)) :
    a * (Real.sqrt P * Real.sqrt S) ≤ Real.sqrt D * Real.sqrt U := by
  have hleft : (a * (Real.sqrt P * Real.sqrt S)) ^ 2 = a ^ 2 * P * S := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hP0, Real.sq_sqrt hS0]
    ring
  have hright : (Real.sqrt D * Real.sqrt U) ^ 2 = D * U := by
    rw [mul_pow, Real.sq_sqrt hD0, Real.sq_sqrt hU0]
  have hsq : (a * (Real.sqrt P * Real.sqrt S)) ^ 2 ≤
      (Real.sqrt D * Real.sqrt U) ^ 2 := by
    rw [hleft, hright]
    calc
      a ^ 2 * P * S ≤ a ^ 2 * P * (D * (J : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hS
        positivity
      _ = D * (a ^ 2 * (J : ℝ) * P) := by ring
      _ = D * (a' * P) := by rw [hsquare]
      _ ≤ D * U := mul_le_mul_of_nonneg_left hP hD0
  have hleft0 : 0 ≤ a * (Real.sqrt P * Real.sqrt S) := by positivity
  have hright0 : 0 ≤ Real.sqrt D * Real.sqrt U := by positivity
  nlinarith

theorem aux_succ_le_of_le_pred {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    k + 1 ≤ n := by
  omega

theorem aux_succ_eq_of_le_pred_not_lt {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n - 1) (hend : ¬ k < n - 1) : k + 1 = n := by
  omega

theorem aux_lMultiplier_seminorm_interior_of_increase {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (hk : γ.k < n - 1)
    {U : ℝ} (hU0 : 0 ≤ U)
    (hinc : kernelSequenceSeminorm n (γ.k + 1)
      (Nat.succ_le_succ (Nat.zero_le γ.k))
      (by omega)
      (aux_increaseDataKernel γ hkn i ι) ≤ ENNReal.ofReal U) :
    kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
      (sandwichKernel γ (lMultiplier γ ι) i) ≤ ENNReal.ofReal
        (Real.sqrt ((2 : ℝ) ^ (9 : ℕ) * C_gaussianDominationCombined) * Real.sqrt U) := by
  classical
  unfold kernelSequenceSeminorm
  refine iSup_le fun J => ?_
  refine iSup_le fun F => ?_
  let ρ : Fin J.1 → MKernel γ.k := fun l =>
    sandwichKernel γ (nMultiplier γ hkn ι) i (l.1 : ℤ)
  let φ : Fin J.1 → ℝ → ℝ := fun l => sigmaMultiplier γ ι i (l.1 : ℤ)
  let a : ℝ := min 1 (Real.rpow (J.1 : ℝ)
    (-1 + (2 : ℝ) ^ ((γ.k : ℤ) - (n : ℤ) + 1)))
  let a' : ℝ := min 1 (Real.rpow (J.1 : ℝ)
    (-1 + (2 : ℝ) ^ (((γ.k + 1 : ℕ) : ℤ) - (n : ℤ) + 1)))
  let P : ℝ := |prismForm n (γ.k + 1) (by omega) (by omega)
    (cauchySchwarzLift ρ φ) (fun r => F.1 r)|
  let S : ℝ := ∑ l : Fin J.1, (eLpNorm (ρ l) 1 volume).toReal
  let D : ℝ := (2 : ℝ) ^ (9 : ℕ) * C_gaussianDominationCombined
  have hρ (l : Fin J.1) : MemW0 (ρ l) := by
    dsimp [ρ]
    exact sandwichKernel_memKernelSequence γ (nMultiplier γ hkn ι)
      (nKernelWellDefinedness γ hkn ι) i (l.1 : ℤ)
  have hφ (l : Fin J.1) : MemW0 (φ l) := by
    dsimp [φ]
    exact sigmaMultiplier_memW0 γ ι i (l.1 : ℤ)
  have hkernel :
      (fun y => ∑ j ∈ Finset.range J.1,
        sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y) =
        cauchySchwarzKernel ρ φ i := by
    calc
      (fun y => ∑ j ∈ Finset.range J.1,
          sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y) =
          fun y => ∑ l : Fin J.1,
            sandwichKernel γ (lMultiplier γ ι) i (l.1 : ℤ) y := by
              funext y
              rw [Finset.sum_fin_eq_sum_range]
              apply Finset.sum_congr rfl
              intro j hj
              simp [Finset.mem_range.mp hj]
      _ = cauchySchwarzKernel ρ φ i :=
        (aux_cauchySchwarzKernel_eq_lMultiplier_partial γ hkn ι i J.1 hk).symm
  have hlift :
      (fun y => ∑ j ∈ Finset.range J.1, aux_increaseDataKernel γ hkn i ι (j : ℤ) y) =
        cauchySchwarzLift ρ φ := by
    calc
      (fun y => ∑ j ∈ Finset.range J.1,
          aux_increaseDataKernel γ hkn i ι (j : ℤ) y) =
          fun y => ∑ l : Fin J.1,
            aux_increaseDataKernel γ hkn i ι (l.1 : ℤ) y := by
              funext y
              rw [Finset.sum_fin_eq_sum_range]
              apply Finset.sum_congr rfl
              intro j hj
              simp [Finset.mem_range.mp hj]
      _ = cauchySchwarzLift ρ φ :=
        (aux_cauchySchwarzLift_eq_increaseData_partial γ hkn ι i J.1).symm
  have hincTerm : ENNReal.ofReal (a' * P) ≤
      kernelSequenceSeminorm n (γ.k + 1) (by omega) (by omega)
        (aux_increaseDataKernel γ hkn i ι) := by
    unfold kernelSequenceSeminorm
    apply le_iSup_of_le J
    apply le_iSup_of_le F
    simp [a', P, hlift]
  have hP : a' * P ≤ U := by
    apply (ENNReal.ofReal_le_ofReal_iff hU0).mp
    exact hincTerm.trans hinc
  have hP0 : 0 ≤ P := abs_nonneg _
  have hS0 : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun l _ => ENNReal.toReal_nonneg
  have hD0 : 0 ≤ D := by
    dsimp [D]
    unfold C_gaussianDominationCombined
    positivity
  have ha : 0 ≤ a := by
    dsimp [a]
    exact le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hweight : Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have hnat : 0 ≤ ((ι.1.1.natAbs : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hS : S ≤ D * (J.1 : ℝ) := by
    have hsum := aux_sum_eLpNorm_sandwichN_toReal_le_two_pow_nine
      (J := J.1) γ hkn i ι
    have hDr : D * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) ≤ D := by
      simpa using mul_le_mul_of_nonneg_left hweight hD0
    calc
      S ≤ (J.1 : ℝ) * (D * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) := by
        simpa [S, ρ, D] using hsum
      _ ≤ (J.1 : ℝ) * D := mul_le_mul_of_nonneg_left hDr (Nat.cast_nonneg _)
      _ = D * (J.1 : ℝ) := by ring
  have hnormal : a ^ 2 * (J.1 : ℝ) = a' := by
    calc
      a ^ 2 * (J.1 : ℝ) = min 1 (Real.rpow (J.1 : ℝ)
          (-1 + (2 : ℝ) ^ ((γ.k : ℤ) - (n : ℤ) + 2))) := by
        simpa [a] using
          aux_interior_normalizer_square (n := n) (k := γ.k) J.2 hk
      _ = a' := by
        dsimp [a']
        congr 2
        congr 1
        ring_nf
  have hCS :
      |prismForm n γ.k γ.one_le_k γ.k_le_n
        (fun y => ∑ j ∈ Finset.range J.1,
          sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y)
        (fun r => F.1 r)| ≤ Real.sqrt P * Real.sqrt S := by
    rw [hkernel]
    simpa [P, S] using cauchySchwarzAtK_bound n γ.k J.1 γ.one_le_k hk
      (by omega) ρ φ hρ hφ i F.1 F.2
  have hreal : a *
      |prismForm n γ.k γ.one_le_k γ.k_le_n
        (fun y => ∑ j ∈ Finset.range J.1,
          sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y)
        (fun r => F.1 r)| ≤ Real.sqrt D * Real.sqrt U := by
    calc
      a * |prismForm n γ.k γ.one_le_k γ.k_le_n
          (fun y => ∑ j ∈ Finset.range J.1,
            sandwichKernel γ (lMultiplier γ ι) i (j : ℤ) y)
          (fun r => F.1 r)| ≤ a * (Real.sqrt P * Real.sqrt S) :=
        mul_le_mul_of_nonneg_left hCS ha
      _ ≤ Real.sqrt D * Real.sqrt U :=
        aux_normalized_cauchy_real ha hP0 hS0 hD0 hU0 hnormal hP hS
  simpa [a, D] using ENNReal.ofReal_le_ofReal hreal


theorem aux_interior_normalizer_square {n k J : ℕ} (hJ : 0 < J)
    (hk : k < n - 1) :
    (min 1 (Real.rpow (J : ℝ)
      (-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)))) ^ 2 * (J : ℝ) =
      min 1 (Real.rpow (J : ℝ)
        (-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2))) := by
  have hJr : 1 ≤ (J : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hJ)
  have hJpos : 0 < (J : ℝ) := lt_of_lt_of_le zero_lt_one hJr
  have hindex : (k : ℤ) - (n : ℤ) + 1 ≤ -1 := by omega
  have ha : (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1) ≤ (1 / 2 : ℝ) := by
    calc
      (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) hindex
      _ = (1 / 2 : ℝ) := by norm_num
  have heK : -1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1) ≤ 0 := by linarith
  have hshift : ((k : ℤ) - (n : ℤ) + 2) =
      ((k : ℤ) - (n : ℤ) + 1) + 1 := by ring
  have haI : (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2) =
      2 * (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1) := by
    rw [hshift, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have heI : -1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2) ≤ 0 := by
    rw [haI]
    linarith
  have hminK : min 1 (Real.rpow (J : ℝ)
      (-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1))) =
      Real.rpow (J : ℝ) (-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)) := by
    exact min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hJr heK)
  have hminI : min 1 (Real.rpow (J : ℝ)
      (-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2))) =
      Real.rpow (J : ℝ) (-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 2)) := by
    exact min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos hJr heI)
  rw [hminK, hminI]
  have hpow2 (e : ℝ) : (Real.rpow (J : ℝ) e) ^ 2 =
      Real.rpow (J : ℝ) (e * 2) := by
    exact (Real.rpow_mul_natCast hJpos.le e 2).symm
  have hadd (a b : ℝ) : Real.rpow (J : ℝ) a * Real.rpow (J : ℝ) b =
      Real.rpow (J : ℝ) (a + b) :=
    (Real.rpow_add hJpos a b).symm
  calc
    (Real.rpow (J : ℝ) (-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1))) ^ 2 * (J : ℝ) =
        Real.rpow (J : ℝ)
          ((-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)) * 2) * (J : ℝ) := by
          rw [hpow2]
    _ = Real.rpow (J : ℝ)
          ((-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)) * 2) *
          Real.rpow (J : ℝ) (1 : ℝ) := by
          congr 1
          exact (Real.rpow_one (J : ℝ)).symm
    _ = Real.rpow (J : ℝ)
          ((-1 + (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)) * 2 + 1) := by
          rw [hadd]
  congr 1
  rw [haI]
  ring

theorem aux_gaussianDominationWeight_tsum_le_fortyNine_div_four :
    (∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m) ≤ (49 / 4 : ℝ) := by
  let q : ℝ := Real.rpow 2 (-(1 / 2 : ℝ))
  let r : ℝ := 5 / 7
  let f : ℕ → ℝ := fun a => r ^ a
  have hrnonneg : 0 ≤ r := by dsimp [r]; norm_num
  have hrlt : ‖r‖ < 1 := by dsimp [r]; norm_num [Real.norm_eq_abs]
  have hfsum : Summable f := by
    dsimp [f]
    exact summable_geometric_of_norm_lt_one hrlt
  have hqnonneg : 0 ≤ q := by
    dsimp [q]
    exact Real.rpow_nonneg (by norm_num) _
  have hqle : q ≤ r := by
    dsimp [q, r]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
    apply (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hterm (a : ℕ) : q ^ a = Real.rpow 2 (-((a : ℝ) / 2)) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hweight (m : Fin 2 → ℕ) :
      aux_gaussianDominationWeight m = q ^ (m 0 + m 1) := by
    unfold aux_gaussianDominationWeight aux_natPairWeight
    convert (hterm (m 0 + m 1)).symm using 1
    congr 1
    ring
  have hpoint (m : Fin 2 → ℕ) :
      aux_gaussianDominationWeight m ≤ f (m 0) * f (m 1) := by
    rw [hweight, pow_add]
    dsimp [f]
    gcongr
  have hprod : Summable (fun m : Fin 2 → ℕ => f (m 0) * f (m 1)) := by
    apply aux_summable_finTwo_product
    · intro a; exact pow_nonneg hrnonneg a
    · intro a; exact pow_nonneg hrnonneg a
    · exact hfsum
    · exact hfsum
  have hweight_sum : Summable aux_gaussianDominationWeight :=
    aux_gaussianDominationWeight_summable
  have hprodPair : Summable (fun z : ℕ × ℕ => f z.1 * f z.2) := by
    refine (aux_finTwoNatEquivProd.symm.summable_iff
      (f := fun m : Fin 2 → ℕ => f (m 0) * f (m 1))).mpr hprod
  have hprod_tsum : (∑' m : Fin 2 → ℕ, f (m 0) * f (m 1)) =
      (∑' a : ℕ, f a) * (∑' a : ℕ, f a) := by
    calc
      (∑' m : Fin 2 → ℕ, f (m 0) * f (m 1)) =
          ∑' z : ℕ × ℕ, f z.1 * f z.2 := by
            exact (aux_finTwoNatEquivProd.symm.tsum_eq
              (fun m : Fin 2 → ℕ => f (m 0) * f (m 1))).symm
      _ = (∑' a : ℕ, f a) * (∑' a : ℕ, f a) :=
        (hfsum.tsum_mul_tsum hfsum hprodPair).symm
  have hftsum : (∑' a : ℕ, f a) = 7 / 2 := by
    dsimp [f, r]
    rw [tsum_geometric_of_norm_lt_one hrlt]
    norm_num
  calc
    (∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m) ≤
        ∑' m : Fin 2 → ℕ, f (m 0) * f (m 1) :=
      Summable.tsum_le_tsum hpoint hweight_sum hprod
    _ = (49 / 4 : ℝ) := by rw [hprod_tsum, hftsum]; norm_num

theorem aux_witness_mass_le_two_pow_nine {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) (ι : MultiplierIndex γ)
    {C : ℝ} (w : aux_GaussianDominationWitness γ hkn i ι C) :
    (w.B.card : ℝ) * ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m ≤
      (2 : ℝ) ^ (9 : ℕ) := by
  calc
    (w.B.card : ℝ) * ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m ≤
        (C_gaussianDominationCombinedCard : ℝ) * (49 / 4 : ℝ) := by
      apply mul_le_mul
      · exact_mod_cast w.card_le
      · exact aux_gaussianDominationWeight_tsum_le_fortyNine_div_four
      · exact tsum_nonneg aux_gaussianDominationWeight_nonneg
      · positivity
    _ ≤ (2 : ℝ) ^ (9 : ℕ) := by
      norm_num [C_gaussianDominationCombinedCard]

theorem aux_eLpNorm_nMultiplier_le_two_pow_nine {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (i : Fin γ.k) (ι : MultiplierIndex γ) (j : ℤ) :
    eLpNorm (nMultiplier γ hkn ι i j) 1 volume ≤ ENNReal.ofReal
      ((2 : ℝ) ^ (9 : ℕ) * C_gaussianDominationCombined *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) := by
  rcases gaussianDominationCombined γ hkn i ι with ⟨w⟩
  have hCGD : 0 ≤ C_gaussianDominationCombined := by
    unfold C_gaussianDominationCombined
    positivity
  have hbase := aux_eLpNorm_nMultiplier_le_witness γ hkn i ι
    hCGD w j
  apply hbase.trans
  apply ENNReal.ofReal_le_ofReal
  have hfac : 0 ≤ C_gaussianDominationCombined *
      Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) :=
    mul_nonneg hCGD (Real.rpow_nonneg (by norm_num) _)
  calc
    (C_gaussianDominationCombined *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) *
        ((w.B.card : ℝ) * ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m) ≤
        (C_gaussianDominationCombined *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ (9 : ℕ) :=
      mul_le_mul_of_nonneg_left (aux_witness_mass_le_two_pow_nine γ hkn i ι w) hfac
    _ = (2 : ℝ) ^ (9 : ℕ) * C_gaussianDominationCombined *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) := by ring

theorem aux_eLpNorm_sandwichN_le_two_pow_nine {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (i : Fin γ.k) (ι : MultiplierIndex γ) (j : ℤ) :
    eLpNorm (sandwichKernel γ (nMultiplier γ hkn ι) i j) 1 volume ≤ ENNReal.ofReal
      ((2 : ℝ) ^ (9 : ℕ) * C_gaussianDominationCombined *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) := by
  rw [aux_eLpNorm_one_sandwichKernel γ (nMultiplier γ hkn ι) i j
    (Auto.aux_memW0_integrable_of_addHaar
      (nKernelWellDefinedness γ hkn ι i j))]
  exact aux_eLpNorm_nMultiplier_le_two_pow_nine γ hkn i ι j

theorem aux_eLpNorm_sandwichN_toReal_le_two_pow_nine {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (i : Fin γ.k) (ι : MultiplierIndex γ) (j : ℤ) :
    (eLpNorm (sandwichKernel γ (nMultiplier γ hkn ι) i j) 1 volume).toReal ≤
      (2 : ℝ) ^ (9 : ℕ) * C_gaussianDominationCombined *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) := by
  let B : ℝ := (2 : ℝ) ^ (9 : ℕ) * C_gaussianDominationCombined *
    Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)
  have hB : 0 ≤ B := by
    dsimp [B]
    unfold C_gaussianDominationCombined
    positivity
  calc
    (eLpNorm (sandwichKernel γ (nMultiplier γ hkn ι) i j) 1 volume).toReal ≤
        (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (aux_eLpNorm_sandwichN_le_two_pow_nine γ hkn i ι j)
    _ = B := ENNReal.toReal_ofReal hB

theorem aux_sum_eLpNorm_sandwichN_toReal_le_two_pow_nine {n J : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (i : Fin γ.k) (ι : MultiplierIndex γ) :
    ∑ l : Fin J,
      (eLpNorm (sandwichKernel γ (nMultiplier γ hkn ι) i (l.1 : ℤ)) 1 volume).toReal ≤
        (J : ℝ) * ((2 : ℝ) ^ (9 : ℕ) * C_gaussianDominationCombined *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) := by
  let B : ℝ := (2 : ℝ) ^ (9 : ℕ) * C_gaussianDominationCombined *
    Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)
  calc
    ∑ l : Fin J,
        (eLpNorm (sandwichKernel γ (nMultiplier γ hkn ι) i (l.1 : ℤ)) 1 volume).toReal ≤
        ∑ _l : Fin J, B := by
          apply Finset.sum_le_sum
          intro l _
          exact aux_eLpNorm_sandwichN_toReal_le_two_pow_nine γ hkn i ι (l.1 : ℤ)
    _ = (J : ℝ) * B := by simp [nsmul_eq_mul]


theorem aux_integral_dominatingGaussianTerm (p : SequencePair)
    (hp : ∀ r : Fin 2, SpacedSequence (p r)) (u : Fin 2) (j : ℤ) :
    (∫ v : RealPlane, aux_dominatingGaussianTerm p u j v) = 1 := by
  unfold aux_dominatingGaussianTerm
  exact aux_integral_twoDimensionalGaussian (fun r => p r j) u
    (fun r => aux_spacedSequence_pos (hp r) j)

theorem aux_integral_witness_level {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) (ι : MultiplierIndex γ)
    {C : ℝ} (w : aux_GaussianDominationWitness γ hkn i ι C)
    (j : ℤ) (m : Fin 2 → ℕ) :
    (∫ v : RealPlane, aux_gaussianDominationWeight m *
      ∑ b ∈ w.B, aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v) =
      (w.B.card : ℝ) * aux_gaussianDominationWeight m := by
  have hfun : (fun v : RealPlane => aux_gaussianDominationWeight m *
      ∑ b ∈ w.B, aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v) =
      fun v => ∑ b ∈ w.B, aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v := by
    funext v
    rw [Finset.mul_sum]
  rw [hfun, integral_finsetSum]
  · calc
      ∑ b ∈ w.B, ∫ v : RealPlane,
          aux_gaussianDominationWeight m *
            aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v =
          ∑ b ∈ w.B, aux_gaussianDominationWeight m := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [integral_const_mul,
              aux_integral_dominatingGaussianTerm (w.scales b m)
                (w.scales_in_A b hb m) (w.orientation b) j]
            ring
      _ = (w.B.card : ℝ) * aux_gaussianDominationWeight m := by
        simp [nsmul_eq_mul]
  · intro b hb
    exact (Auto.aux_memW0_integrable_of_addHaar
      (aux_dominatingGaussianTerm_memW0 (w.scales b m)
        (w.scales_in_A b hb m) (w.orientation b) j)).const_mul _

theorem aux_integral_witness_series {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) (ι : MultiplierIndex γ)
    {C : ℝ} (w : aux_GaussianDominationWitness γ hkn i ι C)
    (j : ℤ) :
    (∫ v : RealPlane, ∑' m : Fin 2 → ℕ,
      aux_gaussianDominationWeight m *
        ∑ b ∈ w.B, aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v) =
      (w.B.card : ℝ) * ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m := by
  let f : (Fin 2 → ℕ) → RealPlane → ℝ := fun m v =>
    aux_gaussianDominationWeight m *
      ∑ b ∈ w.B, aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v
  have hnonneg (m : Fin 2 → ℕ) (v : RealPlane) : 0 ≤ f m v := by
    dsimp [f]
    apply mul_nonneg (aux_gaussianDominationWeight_nonneg m)
    apply Finset.sum_nonneg
    intro b hb
    exact aux_dominatingGaussianTerm_nonneg (w.scales b m)
      (w.scales_in_A b hb m) (w.orientation b) j v
  have hint (m : Fin 2 → ℕ) : Integrable (f m) := by
    have hfun : f m = fun v => ∑ b ∈ w.B, aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v := by
      funext v
      dsimp [f]
      rw [Finset.mul_sum]
    rw [hfun]
    apply integrable_finsetSum
    intro b hb
    exact (Auto.aux_memW0_integrable_of_addHaar
      (aux_dominatingGaussianTerm_memW0 (w.scales b m)
        (w.scales_in_A b hb m) (w.orientation b) j)).const_mul _
  have hint_eq (m : Fin 2 → ℕ) :
      (∫ v : RealPlane, f m v) = (w.B.card : ℝ) * aux_gaussianDominationWeight m := by
    exact aux_integral_witness_level γ hkn i ι w j m
  have hnorm_sum : Summable (fun m : Fin 2 → ℕ => ∫ v : RealPlane, ‖f m v‖) := by
    refine (aux_gaussianDominationWeight_summable.mul_left (w.B.card : ℝ)).congr ?_
    intro m
    symm
    calc
      (∫ v : RealPlane, ‖f m v‖) = ∫ v : RealPlane, f m v := by
        apply integral_congr_ae
        filter_upwards [] with v
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg m v)]
      _ = (w.B.card : ℝ) * aux_gaussianDominationWeight m := hint_eq m
  have hmain := integral_tsum_of_summable_integral_norm hint hnorm_sum
  change (∫ v : RealPlane, ∑' m : Fin 2 → ℕ, f m v) = _
  rw [← hmain]
  calc
    (∑' m : Fin 2 → ℕ, ∫ v : RealPlane, f m v) =
        ∑' m : Fin 2 → ℕ, (w.B.card : ℝ) * aux_gaussianDominationWeight m :=
      tsum_congr hint_eq
    _ = (w.B.card : ℝ) * ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m :=
      tsum_mul_left

theorem aux_nMultiplier_integral_abs_le_witness {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) (ι : MultiplierIndex γ)
    {C : ℝ} (_hC : 0 ≤ C) (w : aux_GaussianDominationWitness γ hkn i ι C)
    (j : ℤ) :
    (∫ v : RealPlane, |nMultiplier γ hkn ι i j v|) ≤
      (C * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) *
        ((w.B.card : ℝ) * ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m) := by
  let T : RealPlane → ℝ := fun v => ∑' m : Fin 2 → ℕ,
    aux_gaussianDominationWeight m *
      ∑ b ∈ w.B, aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v
  let A : ℝ := C * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)
  have hN : Integrable (nMultiplier γ hkn ι i j) :=
    Auto.aux_memW0_integrable_of_addHaar
      (nKernelWellDefinedness γ hkn ι i j)
  have hNabs : Integrable (fun v : RealPlane => |nMultiplier γ hkn ι i j v|) := by
    simpa [Real.norm_eq_abs] using hN.norm
  have hT : Integrable T := by
    simpa [T] using w.series_integrable j
  have hmono : (∫ v : RealPlane, |nMultiplier γ hkn ι i j v|) ≤
      ∫ v : RealPlane, A * T v := by
    refine integral_mono_ae hNabs (hT.const_mul A) (ae_of_all _ fun v => ?_)
    simpa [A, T] using w.estimate j v
  calc
    (∫ v : RealPlane, |nMultiplier γ hkn ι i j v|) ≤ ∫ v : RealPlane, A * T v := hmono
    _ = A * ∫ v : RealPlane, T v := by rw [integral_const_mul]
    _ = A * ((w.B.card : ℝ) * ∑' m : Fin 2 → ℕ,
        aux_gaussianDominationWeight m) := by
      rw [show (∫ v : RealPlane, T v) = (w.B.card : ℝ) *
          ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m from
        aux_integral_witness_series γ hkn i ι w j]

theorem aux_eLpNorm_nMultiplier_le_witness {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) (ι : MultiplierIndex γ)
    {C : ℝ} (hC : 0 ≤ C) (w : aux_GaussianDominationWitness γ hkn i ι C)
    (j : ℤ) :
    eLpNorm (nMultiplier γ hkn ι i j) 1 volume ≤ ENNReal.ofReal
      ((C * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) *
        ((w.B.card : ℝ) * ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m)) := by
  apply aux_eLpNorm_one_le_of_integral_norm_le
    (Auto.aux_memW0_integrable_of_addHaar
      (nKernelWellDefinedness γ hkn ι i j))
  simpa [Real.norm_eq_abs] using
    aux_nMultiplier_integral_abs_le_witness γ hkn i ι hC w j


theorem aux_sandwichKernel_lMultiplier_eq_diagonalConvolution
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (hk : γ.k < n - 1) :
    sandwichKernel γ (lMultiplier γ ι) i j =
      diagonalConvolution (sandwichKernel γ (nMultiplier γ hkn ι) i j) i
        (sigmaMultiplier γ ι i j) := by
  funext y
  unfold sandwichKernel diagonalConvolution
  rw [lMultiplier_eq_nMultiplier_diagonalConvolution γ hkn ι i j hk]
  let A : ℝ := ∏ m ∈ Finset.univ.filter (fun m => m < i),
    gammaGaussian γ m j (y.1 m, y.2 m)
  let B : ℝ := ∏ m ∈ Finset.univ.filter (fun m => i < m),
    gammaGaussian γ m (j - 1) (y.1 m, y.2 m)
  have hA (q : ℝ) :
      (∏ m ∈ Finset.univ.filter (fun m => m < i),
        gammaGaussian γ m j
          (Function.update y.1 i (y.1 i - q) m, Function.update y.2 i (y.2 i - q) m)) = A := by
    dsimp [A]
    apply Finset.prod_congr rfl
    intro m hm
    have hmi : m < i := (Finset.mem_filter.mp hm).2
    simp [ne_of_lt hmi]
  have hB (q : ℝ) :
      (∏ m ∈ Finset.univ.filter (fun m => i < m),
        gammaGaussian γ m (j - 1)
          (Function.update y.1 i (y.1 i - q) m, Function.update y.2 i (y.2 i - q) m)) = B := by
    dsimp [B]
    apply Finset.prod_congr rfl
    intro m hm
    have him : i < m := (Finset.mem_filter.mp hm).2
    simp [ne_of_gt him]
  change (A * (∫ p : ℝ,
      nMultiplier γ hkn ι i j (y.1 i - p, y.2 i - p) * sigmaMultiplier γ ι i j p)) * B =
    ∫ q : ℝ,
      ((∏ m ∈ Finset.univ.filter (fun m => m < i),
          gammaGaussian γ m j
            (Function.update y.1 i (y.1 i - q) m, Function.update y.2 i (y.2 i - q) m)) *
        nMultiplier γ hkn ι i j
          (Function.update y.1 i (y.1 i - q) i, Function.update y.2 i (y.2 i - q) i) *
        ∏ m ∈ Finset.univ.filter (fun m => i < m),
          gammaGaussian γ m (j - 1)
            (Function.update y.1 i (y.1 i - q) m, Function.update y.2 i (y.2 i - q) m)) *
        sigmaMultiplier γ ι i j q
  simp_rw [hA, hB]
  simp only [Function.update_self]
  calc
    (A * (∫ p : ℝ,
        nMultiplier γ hkn ι i j (y.1 i - p, y.2 i - p) * sigmaMultiplier γ ι i j p)) * B =
        ∫ p : ℝ, (A *
          (nMultiplier γ hkn ι i j (y.1 i - p, y.2 i - p) * sigmaMultiplier γ ι i j p)) * B := by
      rw [← integral_const_mul, ← integral_mul_const]
    _ = ∫ q : ℝ, (A * nMultiplier γ hkn ι i j (y.1 i - q, y.2 i - q) * B) *
        sigmaMultiplier γ ι i j q := by
      apply integral_congr_ae
      filter_upwards [] with q
      ring

theorem aux_sandwichKernel_eq_diagonalConvolution_of_repr
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (φ : ℝ → ℝ)
    (hL : lMultiplier γ ι i j = fun v =>
      ∫ p : ℝ, nMultiplier γ hkn ι i j (v.1 - p, v.2 - p) * φ p) :
    sandwichKernel γ (lMultiplier γ ι) i j =
      diagonalConvolution (sandwichKernel γ (nMultiplier γ hkn ι) i j) i φ := by
  funext y
  unfold sandwichKernel diagonalConvolution
  rw [hL]
  let A : ℝ := ∏ m ∈ Finset.univ.filter (fun m => m < i),
    gammaGaussian γ m j (y.1 m, y.2 m)
  let B : ℝ := ∏ m ∈ Finset.univ.filter (fun m => i < m),
    gammaGaussian γ m (j - 1) (y.1 m, y.2 m)
  have hA (q : ℝ) :
      (∏ m ∈ Finset.univ.filter (fun m => m < i),
        gammaGaussian γ m j
          (Function.update y.1 i (y.1 i - q) m, Function.update y.2 i (y.2 i - q) m)) = A := by
    dsimp [A]
    apply Finset.prod_congr rfl
    intro m hm
    have hmi : m < i := (Finset.mem_filter.mp hm).2
    simp [ne_of_lt hmi]
  have hB (q : ℝ) :
      (∏ m ∈ Finset.univ.filter (fun m => i < m),
        gammaGaussian γ m (j - 1)
          (Function.update y.1 i (y.1 i - q) m, Function.update y.2 i (y.2 i - q) m)) = B := by
    dsimp [B]
    apply Finset.prod_congr rfl
    intro m hm
    have him : i < m := (Finset.mem_filter.mp hm).2
    simp [ne_of_gt him]
  change (A * (∫ p : ℝ,
      nMultiplier γ hkn ι i j (y.1 i - p, y.2 i - p) * φ p)) * B =
    ∫ q : ℝ,
      ((∏ m ∈ Finset.univ.filter (fun m => m < i),
          gammaGaussian γ m j
            (Function.update y.1 i (y.1 i - q) m, Function.update y.2 i (y.2 i - q) m)) *
        nMultiplier γ hkn ι i j
          (Function.update y.1 i (y.1 i - q) i, Function.update y.2 i (y.2 i - q) i) *
        ∏ m ∈ Finset.univ.filter (fun m => i < m),
          gammaGaussian γ m (j - 1)
            (Function.update y.1 i (y.1 i - q) m, Function.update y.2 i (y.2 i - q) m)) * φ q
  simp_rw [hA, hB]
  simp only [Function.update_self]
  calc
    (A * (∫ p : ℝ,
        nMultiplier γ hkn ι i j (y.1 i - p, y.2 i - p) * φ p)) * B =
        ∫ p : ℝ, (A *
          (nMultiplier γ hkn ι i j (y.1 i - p, y.2 i - p) * φ p)) * B := by
      rw [← integral_const_mul, ← integral_mul_const]
    _ = ∫ q : ℝ, (A * nMultiplier γ hkn ι i j (y.1 i - q, y.2 i - q) * B) * φ q := by
      apply integral_congr_ae
      filter_upwards [] with q
      ring

theorem aux_cauchySchwarzKernel_eq_lMultiplier_partial
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (J : ℕ) (hk : γ.k < n - 1) :
    cauchySchwarzKernel
      (fun l : Fin J => sandwichKernel γ (nMultiplier γ hkn ι) i (l.1 : ℤ))
      (fun l : Fin J => sigmaMultiplier γ ι i (l.1 : ℤ)) i =
      fun y => ∑ l : Fin J, sandwichKernel γ (lMultiplier γ ι) i (l.1 : ℤ) y := by
  funext y
  unfold cauchySchwarzKernel
  apply Finset.sum_congr rfl
  intro l _
  exact (congrFun (aux_sandwichKernel_lMultiplier_eq_diagonalConvolution
    γ hkn ι i (l.1 : ℤ) hk) y).symm

theorem aux_cauchySchwarzLift_eq_increaseData_partial
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (J : ℕ) :
    cauchySchwarzLift
      (fun l : Fin J => sandwichKernel γ (nMultiplier γ hkn ι) i (l.1 : ℤ))
      (fun l : Fin J => sigmaMultiplier γ ι i (l.1 : ℤ)) =
      fun y => ∑ l : Fin J, aux_increaseDataKernel γ hkn i ι (l.1 : ℤ) y := by
  funext y
  unfold cauchySchwarzLift aux_increaseDataKernel sandwichKernel
  apply Finset.sum_congr rfl
  intro l _
  let A : ℝ := ∏ m ∈ Finset.univ.filter (fun m => m < i),
    gammaGaussian γ m (l.1 : ℤ) (y.1 m.castSucc, y.2 m.castSucc)
  let B : ℝ := ∏ m ∈ Finset.univ.filter (fun m => i < m),
    gammaGaussian γ m ((l.1 : ℤ) - 1) (y.1 m.castSucc, y.2 m.castSucc)
  have hA : 0 ≤ A := by
    dsimp [A]
    apply Finset.prod_nonneg
    intro m _
    exact Auto.aux_gammaGaussian_nonneg γ m (l.1 : ℤ) _
  have hB : 0 ≤ B := by
    dsimp [B]
    apply Finset.prod_nonneg
    intro m _
    exact Auto.aux_gammaGaussian_nonneg γ m ((l.1 : ℤ) - 1) _
  change |A * nMultiplier γ hkn ι i (l.1 : ℤ)
      (y.1 i.castSucc, y.2 i.castSucc) * B| *
        tensorSquare (sigmaMultiplier γ ι i (l.1 : ℤ))
          (y.1 (Fin.last γ.k), y.2 (Fin.last γ.k)) =
      A * |nMultiplier γ hkn ι i (l.1 : ℤ)
        (y.1 i.castSucc, y.2 i.castSucc)| * B *
        tensorSquare (sigmaMultiplier γ ι i (l.1 : ℤ))
          (y.1 (Fin.last γ.k), y.2 (Fin.last γ.k))
  rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]

theorem aux_doublyCauchySchwarzKernel_eq_lMultiplier_partial
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (J : ℕ) (hk : ¬ γ.k < n - 1) :
    doublyCauchySchwarzKernel
      (fun l : Fin J => sandwichKernel γ (nMultiplier γ hkn ι) i (l.1 : ℤ))
      (fun l => sigmaMultiplier γ ι i (l.1 : ℤ)) i =
      fun y => ∑ l : Fin J, sandwichKernel γ (lMultiplier γ ι) i (l.1 : ℤ) y := by
  funext y
  unfold doublyCauchySchwarzKernel
  apply Finset.sum_congr rfl
  intro l _
  exact (congrFun
    (aux_sandwichKernel_eq_diagonalConvolution_of_repr γ hkn ι i (l.1 : ℤ)
      (realConvolution (sigmaMultiplier γ ι i (l.1 : ℤ))
        (sigmaMultiplier γ ι i (l.1 : ℤ)))
      (lMultiplier_eq_nMultiplier_diagonalConvolution_endpoint γ hkn ι i (l.1 : ℤ) hk)) y).symm


end
end aux_increaseDataDiagonal
noncomputable def C_inductPositiveTermsByInduction (n : ℕ) : ℕ → ℝ
  | 0 => (2 : ℝ) + n
  | Nat.succ 0 =>
      (2 : ℝ) + ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (10 : ℕ) *
        C_inductPositiveTermsImplyIncreaseData * C_inductPositiveTermsByInduction n 0
  | Nat.succ (Nat.succ r) =>
      (2 : ℝ) + ((n - (r + 2) : ℕ) : ℝ) * (2 : ℝ) ^ (15 : ℕ) *
      Real.sqrt C_gaussianDominationCombined *
        Real.sqrt
          (C_inductPositiveTermsImplyIncreaseData *
            C_inductPositiveTermsByInduction n (r + 1))
theorem aux_one_le_C_inductPositiveTermsByInduction (n r : ℕ) :
    1 ≤ C_inductPositiveTermsByInduction n r := by
  induction r with
  | zero =>
      change (1 : ℝ) ≤ 2 + (n : ℝ)
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
  | succ r ih =>
      cases r with
      | zero =>
          simp only [C_inductPositiveTermsByInduction]
          have hinc : 0 ≤ C_inductPositiveTermsImplyIncreaseData :=
            aux_C_inductPositiveTermsImplyIncreaseData_pos.le
          have hnonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (10 : ℕ) *
              C_inductPositiveTermsImplyIncreaseData * ((2 : ℝ) + n) := by
            positivity
          linarith
      | succ r =>
          simp only [C_inductPositiveTermsByInduction]
          have hprev : 0 ≤ C_inductPositiveTermsByInduction n (r + 1) := by
            linarith
          have hinc : 0 ≤ C_inductPositiveTermsImplyIncreaseData :=
            aux_C_inductPositiveTermsImplyIncreaseData_pos.le
          have hnonneg : 0 ≤ ((n - (r + 2) : ℕ) : ℝ) * (2 : ℝ) ^ (15 : ℕ) *
              Real.sqrt C_gaussianDominationCombined *
                Real.sqrt
                  (C_inductPositiveTermsImplyIncreaseData *
                    C_inductPositiveTermsByInduction n (r + 1)) := by
            positivity
          linarith
namespace aux_inductPositiveTermsByInduction
end aux_inductPositiveTermsByInduction
namespace aux_betterInduction
def A : ℝ :=
  (2 : ℝ) ^ (15 : ℕ) *
    Real.sqrt
      (C_gaussianDominationCombined * C_inductPositiveTermsImplyIncreaseData)
end aux_betterInduction
end
end Auto


