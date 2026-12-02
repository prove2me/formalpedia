-- Prove2me | solution 1 for UnitaryProducts.PaperProof.ex_unit_transfer_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:26:34.359693+00:00
-- url     : https://prove2.me/submissions/c89bd5c2-a3f6-4022-8135-862ae2fbb1f7

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Theorems.hex_aa.hex_49.Thm_UnitaryProducts_PaperProof_ex_unit_transfer_chain
public import Theorems.hex_47.hex_25.Thm_UnitaryProducts_Paper_hasSampleWidth_iff


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (w : ℝ) (hw : w < 2 * π)
    (H U : ℝ → 𝕄) (T k : ℕ) (hT1 : 0 < T) (hH : IsTimeDepHamiltonian H)
    (L : ℝ) (hder : HasLipschitzDerivative H (derivWithin H (Icc (0 : ℝ) 1)) L)
    (hdiff : HasSampleWidth H T w)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (P Q : 𝕄) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPc : Commute P (H 0)) (hQc : Commute Q (H 1))
    (C : NNReal) (δ : ℝ) (hδ : 0 < δ)
    (hcont : ‖(1 - Q) * U T * P‖ ≤ (C : ℝ) / T) :
    let σ := ⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card
    2 * ((C : ℝ) + hamiltonianEnergy w L H) / δ ≤ T →
      Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ ≤ δ / (2 * T) →
      ‖(1 - Q) * (unitProduct (fun s ↦ scalarEntryMap (truncBits k) (H s)) T).1 * P‖ ≤ δ := by
  have hc : DifferentiableOn ℝ H (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hder.1 s hs).differentiableWithinAt
  have hlip := hder.2
  have hdiff := (hasSampleWidth_iff hH).1 hdiff
  intro σ hbudget hbits
  have hchain := ex_unit_transfer_chain w hw H U T k hT1 hH hc L hlip hdiff hU
    P Q hP hQ hPc hQc C δ hδ hcont hbudget hbits
  exact (hchain.1.trans (hchain.2.1.trans
    (hchain.2.2.1.trans hchain.2.2.2.1))).trans_eq hchain.2.2.2.2
end UnitaryProducts.PaperProof
