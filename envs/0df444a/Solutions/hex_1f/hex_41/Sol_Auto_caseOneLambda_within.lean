-- Prove2me | solution 1 for Auto.caseOneLambda_within
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:11.264133+00:00
-- url     : https://prove2.me/submissions/fe7723c3-4db4-4e71-8e07-bfc2a95985e9

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_b9.Thm_Auto_aux_withinSequenceDistance_of_sequenceDistance_le
public import Theorems.hex_68.hex_e9.Thm_Auto_caseOne_within_shift
public import Theorems.hex_6a.hex_7e.Thm_Auto_aux_withinSequenceDistance_trans
public import Theorems.hex_f9.hex_0e.Thm_Auto_sequenceDistance_pow_two_smul_le
public import Theorems.hex_d3.hex_a0.Thm_Auto_shift_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ)
    (i : Fin γ.k) :
    WithinSequenceDistance (γ.scales i 1) (caseOneLambda γ ι i)
      (geometricDelta γ + ι.1.1.natAbs) := by
  let a : ℤ → ℝ := γ.scales i 1
  let d : ℕ := geometricDelta γ
  let h : ℤ := ι.1.1
  let ashift : ℤ → ℝ := fun j => a (j + (d : ℤ))
  have ha : SpacedSequence a := γ.scales_spaced i 1
  have hashift : SpacedSequence ashift := shift_mem_A ha _
  have hshift : WithinSequenceDistance a ashift d := caseOne_within_shift a ha d
  have hpow_dist : SequenceDistance ashift (fun j => (2 : ℝ) ^ h * ashift j) ≤
      (h.natAbs : WithTop ℕ) := sequenceDistance_pow_two_smul_le hashift h
  have hpow : WithinSequenceDistance ashift (fun j => (2 : ℝ) ^ h * ashift j) h.natAbs :=
    aux_withinSequenceDistance_of_sequenceDistance_le hashift hpow_dist
  change WithinSequenceDistance (γ.scales i 1)
    (fun j => (2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
    (geometricDelta γ + ι.1.1.natAbs)
  simpa [a, d, h, ashift] using aux_withinSequenceDistance_trans hshift hpow
end Auto
