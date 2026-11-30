-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_caseTwo_occurrence_by_orientation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:06.290862+00:00
-- url     : https://prove2.me/submissions/5ea18d82-839e-4173-aa36-a41530eca023

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    (P : Multiset (SequencePair × Fin 2)) (q : SequencePair × Fin 2)
    (hq : q ∈ P) (R : ℝ → ℝ) (D : ℝ)
    (S : SequencePair × Fin 2 → ℝ)
    (hzero : q.2 = 0 →
      (∫ p : ℝ, |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) ≤ D * S q)
    (hone : q.2 = 1 →
      (∫ p : ℝ, |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) ≤ D * S q) :
    (∫ p : ℝ, |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) ≤ D * S q := by
  have _hkn : γ.k ≤ n - 1 := hkn
  have _ι : MultiplierIndex γ := ι
  have _i : Fin γ.k := i
  have _hq : q ∈ P := hq
  have hcases : q.2.val = 0 ∨ q.2.val = 1 := by omega
  rcases hcases with hq0 | hq1
  · apply hzero
    apply Fin.ext
    simpa using hq0
  · apply hone
    apply Fin.ext
    simpa using hq1
end Auto.aux_caseTwo
