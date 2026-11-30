-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Witness.caseTwo_witness_side_conditions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:32:44.962425+00:00
-- url     : https://prove2.me/submissions/ef6b0163-52d4-4acc-bc54-e96b8f2b53f4

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_5f.hex_f1.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoB_card
public import Theorems.hex_1a.hex_33.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoScales_spaced
public import Theorems.hex_93.hex_b7.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoScales_distance_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Witness
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) (h : ℕ) (hlam_mem : SpacedSequence lam)
    (hlam : WithinSequenceDistance (γ.scales i 1) lam (geometricDelta γ + h)) :
    caseTwoB.card ≤ C_gaussianDominationCombinedCard ∧
      (∀ b ∈ caseTwoB, ∀ m : Fin 2 → ℕ, ∀ r : Fin 2,
        SpacedSequence (caseTwoScales γ i lam b m r)) ∧
      (∀ b ∈ caseTwoB, ∀ m : Fin 2 → ℕ,
        sequencePairDistance (caseTwoScales γ i lam b m) ≤
          (C_gaussianDominationCombinedDistance : WithTop ℕ) *
            ((geometricDelta γ + h + aux_natPairWeight m : ℕ) : WithTop ℕ)) := by
  refine ⟨caseTwoB_card, ?_, ?_⟩
  · intro b _ m r
    exact caseTwoScales_spaced γ i lam hlam_mem b m r
  · intro b _ m
    exact caseTwoScales_distance_bound γ i lam h hlam_mem hlam b m
end Auto.aux_caseTwo.ScratchCase2Witness
