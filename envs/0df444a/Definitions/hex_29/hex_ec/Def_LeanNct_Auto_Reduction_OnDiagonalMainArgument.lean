-- Prove2me | Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
-- name    : LeanNct_Auto_Reduction_OnDiagonalMainArgument
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:19:58.053408+00:00
-- url     : https://prove2.me/theorems/29ec9e30-42b2-5bee-9514-1ade139bc70b
-- title:
--   On Diagonal Main Argument
-- statement:
--   Definitions and structural lemmas for On Diagonal Main Argument, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A

set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
noncomputable def aux_reductionNu (n : ℕ) : ℝ :=
  if n = 2 then -1 else -(1 / 2 : ℝ)
structure ReductionScaleTriple (a : ℤ → ℝ) where
  left : ℤ → ℝ
  right : ℤ → ℝ
  orientation : Fin 2
  left_spaced : SpacedSequence left
  right_spaced : SpacedSequence right
  left_distance : SequenceDistance a left ≤ (1 : WithTop ℕ)
  right_distance : SequenceDistance a right ≤ (1 : WithTop ℕ)
  left_le_base : ∀ j : ℤ, left j ≤ a j
  right_le_base : ∀ j : ℤ, right j ≤ a j
structure ReductionData where
  a : ℤ → ℝ
  a_spaced : SpacedSequence a
  triples : Finset (ReductionScaleTriple a)
  triples_card : triples.card ≤ 5
  kernel : ℤ → RealPlane → ℝ
  kernel_memW0 : ∀ j : ℤ, MemW0 (kernel j)
  diagonal_cancellation : ∀ (j : ℤ) (ξ : ℝ),
    aux_fourierPlane (kernel j) (ξ, -ξ) = 0
  kernel_decay : ∀ j v, |kernel j v| ≤
    ∑ q ∈ triples,
      scaledBracketBumpReal (3 / 2 : ℝ) (q.left j) ((W q.orientation v).1) *
        scaledBracketBumpReal (3 / 2 : ℝ) (q.right j) ((W q.orientation v).2)
noncomputable def rhoLowerScale (a : ℤ → ℝ) (h : ℕ) (j : ℤ) : ℝ :=
  if h = 0 then a (j - 1) else (2 : ℝ) ^ (h - 1) * a j
noncomputable def rhoUpperScale (a : ℤ → ℝ) (h : ℕ) (j : ℤ) : ℝ :=
  (2 : ℝ) ^ h * a j
noncomputable def rhoGaussianLowerScale (a : ℤ → ℝ) (h : ℕ) (j : ℤ) : ℝ :=
  (2 : ℝ) ^ h * a (j - 1)
noncomputable def rhoGaussianUpperScale (a : ℤ → ℝ) (h : ℕ) (j : ℤ) : ℝ :=
  (2 : ℝ) ^ h * a j
noncomputable def rhoKernel (n : ℕ) (a : ℤ → ℝ) (h : ℕ) (j : ℤ) : ℝ → ℝ :=
  fun x => (fourScaleGaussianRho
    (FourierTransform.fourier (fun y : ℝ => (standardBump y : ℂ)))
    (rhoGaussianLowerScale a h j) (rhoGaussianUpperScale a h j)
    (rhoLowerScale a h j) (rhoUpperScale a h j) (aux_reductionNu n) x).re
noncomputable def reductionNKernel (n : ℕ) (D : ReductionData) (h : ℕ) (j : ℤ) :
    RealPlane → ℝ :=
  fun v => ∫ p : ℝ, D.kernel j (v.1 - p, v.2 - p) * rhoKernel n D.a h j p
noncomputable def reductionSigma (D : ReductionData) (h : ℕ) (j : ℤ) : ℝ → ℝ :=
  squareRootGaussianDifference (fun r => (2 : ℝ) ^ h * D.a r)
    (smul_mem_A D.a_spaced (by positivity)) j
noncomputable def reductionMajorantKernel (n : ℕ) (D : ReductionData) (h : ℕ) (j : ℤ) :
    MKernel 2 :=
  fun y => |reductionNKernel n D h j (y.1 0, y.2 0)| *
    reductionSigma D h j (y.1 1) * reductionSigma D h j (y.2 1)
noncomputable def gaussianExpansionPair (beta : SequencePair) (m : Fin 2 → ℕ) : SequencePair :=
  fun r j => (2 : ℝ) ^ (m r) * beta r j
noncomputable def gaussianExpansionWeight (m : Fin 2 → ℕ) : ℝ :=
  Real.rpow 2 (-((m 0 + m 1 : ℕ) : ℝ) / 6)
noncomputable def C_rhoKernelsReduction : ℝ :=
  (2 : ℝ) ^ (21 : ℕ) *
    (C_meanFourScaleGaussianKernel 2 + C_fourScaleGaussianKernel 2)
noncomputable def aux_reductionBracketLambda (D : ReductionData) (h : ℕ) :
    ℤ → ℝ := fun j => (2 : ℝ) ^ h * D.a j
noncomputable def aux_reductionBracketPrev (D : ReductionData) : ℤ → ℝ :=
  fun j => D.a (j - 1)
noncomputable def aux_reductionBracketMax
    (a b : ℤ → ℝ) : ℤ → ℝ := fun j => max (a j) (b j)
noncomputable def aux_reductionBracketOrientation
    (D : ReductionData) (h : ℕ) (b : ReductionScaleTriple D.a × Fin 8) : Fin 2 :=
  if h = 0 then
    if b.1.orientation = 0 then
      match b.2.1 with
      | 0 | 1 | 4 | 5 => 0
      | _ => 1
    else 1
  else
    if b.1.orientation = 0 then
      match b.2.1 with
      | 1 | 2 => 0
      | _ => 1
    else 1
noncomputable def aux_reductionBracketScales
    (D : ReductionData) (h : ℕ) (b : ReductionScaleTriple D.a × Fin 8) :
    SequencePair :=
  let q := b.1
  let lam := aux_reductionBracketLambda D h
  let d0 := aux_reductionBracketPrev D
  let d1 := D.a
  let r00 := aux_reductionBracketMax d0 q.left
  let r01 := aux_reductionBracketMax d0 q.right
  let r10 := aux_reductionBracketMax d1 q.left
  let r11 := aux_reductionBracketMax d1 q.right
  if h = 0 then
    if q.orientation = 0 then
      match b.2.1 with
      | 0 => fun r => if r = 0 then r00 else q.right
      | 1 => fun r => if r = 0 then q.left else r01
      | 2 => fun r => if r = 0 then r00 else q.right
      | 3 => fun r => if r = 0 then r01 else q.left
      | 4 => fun r => if r = 0 then r10 else q.right
      | 5 => fun r => if r = 0 then q.left else r11
      | 6 => fun r => if r = 0 then r10 else q.right
      | _ => fun r => if r = 0 then r11 else q.left
    else
      match b.2.1 with
      | 0 => fun r => if r = 0 then r00 else q.right
      | 1 => fun r => if r = 0 then r10 else q.right
      | _ => fun r => if r = 0 then q.left else q.right
  else
    if q.orientation = 0 then
      match b.2.1 with
      | 0 => fun r => if r = 0 then lam else aux_reductionBracketMax q.left q.right
      | 1 => fun r => if r = 0 then lam else q.right
      | 2 => fun r => if r = 0 then q.left else lam
      | 3 => fun r => if r = 0 then lam else q.right
      | 4 => fun r => if r = 0 then lam else q.left
      | _ => fun r => if r = 0 then q.left else q.right
    else
      match b.2.1 with
      | 0 | 1 => fun r => if r = 0 then lam else q.right
      | _ => fun r => if r = 0 then q.left else q.right
def C_increaseDataBracketDominationCard : ℕ := 2 ^ 6
noncomputable def C_increaseDataBracketDomination : ℝ :=
  (2 : ℝ) ^ (10 : ℕ) * C_rhoKernelsReduction
noncomputable def aux_reductionBracketTerm (D : ReductionData) (h : ℕ)
    (b : ReductionScaleTriple D.a × Fin 8) (j : ℤ) (v : RealPlane) : ℝ :=
  scaledBracketBumpReal (7 / 6 : ℝ) (aux_reductionBracketScales D h b 0 j)
      ((W (aux_reductionBracketOrientation D h b) v).1) *
    scaledBracketBumpReal (7 / 6 : ℝ) (aux_reductionBracketScales D h b 1 j)
      ((W (aux_reductionBracketOrientation D h b) v).2)
noncomputable def aux_reduction_hzero_integrand (D : ReductionData)
    (q : ReductionScaleTriple D.a) (j : ℤ) (w0 w1 p : ℝ) : ℝ :=
  if q.orientation = 0 then
    scaledBracketBumpReal (7 / 6 : ℝ) (D.a (j - 1)) (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p) +
      scaledBracketBumpReal (7 / 6 : ℝ) (D.a j) (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p)
  else
    scaledBracketBumpReal (7 / 6 : ℝ) (D.a (j - 1)) (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1) +
      scaledBracketBumpReal (7 / 6 : ℝ) (D.a j) (w0 + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
        scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1)
noncomputable def aux_reduction_hzero_kernel_factor
    (q : ReductionScaleTriple a) (j : ℤ) (w1 p : ℝ) : ℝ :=
  if q.orientation = 0 then
    scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (w1 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (w1 - p)
  else
    scaledBracketBumpReal (7 / 6 : ℝ) (q.left j) (Real.sqrt 2 * p) *
      scaledBracketBumpReal (7 / 6 : ℝ) (q.right j) (Real.sqrt 2 * w1)
structure aux_ReductionBracketDominationWitness {n : ℕ} (D : ReductionData)
    (h : ℕ) where
  B : Finset (ReductionScaleTriple D.a × Fin 8)
  card_le : B.card ≤ C_increaseDataBracketDominationCard
  orientation : ReductionScaleTriple D.a × Fin 8 → Fin 2
  scales : ReductionScaleTriple D.a × Fin 8 → SequencePair
  scales_in_A : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (scales b r)
  base_distance : ∀ b ∈ B, ∀ r : Fin 2,
    SequenceDistance D.a (scales b r) ≤ ((1 + h : ℕ) : WithTop ℕ)
  pair_distance : ∀ b ∈ B,
    sequencePairDistance (scales b) ≤ ((2 * (1 + h) : ℕ) : WithTop ℕ)
  estimate : ∀ j : ℤ, ∀ v : RealPlane,
    |reductionNKernel n D h j v| ≤
      C_increaseDataBracketDomination * Real.rpow 2 (-(h : ℝ) / 3) *
        ∑ b ∈ B,
          scaledBracketBumpReal (7 / 6 : ℝ) (scales b 0 j) ((W (orientation b) v).1) *
            scaledBracketBumpReal (7 / 6 : ℝ) (scales b 1 j) ((W (orientation b) v).2)
noncomputable def C_increaseDataGaussianExpansion : ℝ :=
  (2 : ℝ) ^ (3 : ℕ) * C_gaussianDomination ^ (2 : ℕ) *
    C_increaseDataBracketDomination
structure aux_ReductionGaussianExpansionWitness {n : ℕ} (D : ReductionData)
    (h : ℕ) where
  bracket : aux_ReductionBracketDominationWitness (n := n) D h
  scales_in_A : ∀ b ∈ bracket.B, ∀ m : Fin 2 → ℕ, ∀ r : Fin 2,
    SpacedSequence (gaussianExpansionPair (bracket.scales b) m r)
  pair_distance : ∀ b ∈ bracket.B, ∀ m : Fin 2 → ℕ,
    sequencePairDistance (gaussianExpansionPair (bracket.scales b) m) ≤
      ((2 * (1 + h) + m 0 + m 1 : ℕ) : WithTop ℕ)
  estimate : ∀ j : ℤ, ∀ v : RealPlane,
    |reductionNKernel n D h j v| ≤
      C_increaseDataGaussianExpansion * Real.rpow 2 (-(h : ℝ) / 3) *
        ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          ∑ b ∈ bracket.B,
            twoDimensionalGaussian
              (fun r => gaussianExpansionPair (bracket.scales b) m r j)
              (bracket.orientation b) v
  series_summable : ∀ j : ℤ, ∀ v : RealPlane,
    Summable (fun m : Fin 2 → ℕ => gaussianExpansionWeight m *
      ∑ b ∈ bracket.B,
        twoDimensionalGaussian
          (fun r => gaussianExpansionPair (bracket.scales b) m r j)
          (bracket.orientation b) v)
  series_integrable : ∀ j : ℤ,
    Integrable (fun v : RealPlane => ∑' m : Fin 2 → ℕ,
      gaussianExpansionWeight m *
        ∑ b ∈ bracket.B,
          twoDimensionalGaussian
            (fun r => gaussianExpansionPair (bracket.scales b) m r j)
            (bracket.orientation b) v)
noncomputable def C_nReduction : ℝ := (2 : ℝ) ^ (9 : ℕ) * C_rhoKernelsReduction
noncomputable def aux_reductionBasePlaneEquiv :
    (RealVector 1 × RealVector 1) ≃L[ℝ] RealPlane :=
  (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)).prodCongr
    (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ))
noncomputable def aux_reductionBase (n : ℕ) (D : ReductionData) (h : ℕ) (j : ℤ) :
    MKernel 1 :=
  fun x => |reductionNKernel n D h j (x.1 0, x.2 0)|
noncomputable def aux_reductionFinTwoNatEnum : ℕ ≃ (Fin 2 → ℕ) :=
  (aux_finTwoNatEquivProd.trans Nat.pairEquiv).symm
noncomputable def aux_reductionGaussianSum {n : ℕ} (D : ReductionData) (h : ℕ)
    (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (m : Fin 2 → ℕ) (j : ℤ) : MKernel 1 :=
  fun x => ∑ b ∈ w.bracket.B,
    twoDimensionalGaussian
      (fun r => gaussianExpansionPair (w.bracket.scales b) m r j)
      (w.bracket.orientation b) (x.1 0, x.2 0)
noncomputable def aux_reductionGaussianTerm {n : ℕ} (D : ReductionData) (h : ℕ)
    (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (N : ℕ) (j : ℤ) : MKernel 1 :=
  fun x => C_increaseDataGaussianExpansion * Real.rpow 2 (-((h : ℝ) / 3)) *
    gaussianExpansionWeight (aux_reductionFinTwoNatEnum N) *
    aux_reductionGaussianSum D h w (aux_reductionFinTwoNatEnum N) j x
noncomputable def aux_reductionSigmaScalePair (D : ReductionData) (h : ℕ) :
    SequencePair :=
  fun _ r => (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ h * D.a r)
theorem aux_reductionSigmaScalePair_spaced (D : ReductionData) (h : ℕ) (r : Fin 2) :
    SpacedSequence (aux_reductionSigmaScalePair D h r) := by
  unfold aux_reductionSigmaScalePair
  apply smul_mem_A
  · apply smul_mem_A D.a_spaced
    positivity
  · exact inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
theorem aux_reductionSequenceDistance_self_lt_top (a : ℤ → ℝ) :
    SequenceDistance a a < ⊤ := by
  apply lt_of_le_of_lt (aux_sequenceDistance_le_of_within (a := a) (b := a) (k := 0) ?_)
    (WithTop.coe_lt_top 0)
  intro j
  simp
noncomputable def aux_reductionGamma {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) :
    GeometricParameters n where
  k := 2
  one_le_k := by omega
  k_le_n := hn
  orientation := Fin.lastCases 0 (fun _ => w.bracket.orientation b)
  scales := Fin.lastCases (aux_reductionSigmaScalePair D h)
    (fun _ => gaussianExpansionPair (w.bracket.scales b) m)
  scales_spaced := by
    intro i r
    refine Fin.lastCases ?_ (fun q => ?_) i
    · simpa only [Fin.lastCases_last] using aux_reductionSigmaScalePair_spaced D h r
    · simpa only [Fin.lastCases_castSucc] using w.scales_in_A b hb m r
  finite_distance := by
    intro i
    refine Fin.lastCases ?_ (fun q => ?_) i
    · change SequenceDistance (fun r => (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ h * D.a r))
        (fun r => (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ h * D.a r)) < ⊤
      exact aux_reductionSequenceDistance_self_lt_top _
    · simpa only [Fin.lastCases_castSucc, sequencePairDistance] using
        lt_of_le_of_lt (w.pair_distance b hb m) (WithTop.coe_lt_top _)
noncomputable def C_increaseDataReduction : ℝ :=
  (2 : ℝ) ^ (22 : ℕ) * C_inductPositiveTermsTheorem *
    C_increaseDataGaussianExpansion * C_increaseDataBracketDominationCard
end
end Auto


