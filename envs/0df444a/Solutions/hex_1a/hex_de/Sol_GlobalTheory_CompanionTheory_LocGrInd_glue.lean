-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocGrInd.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:38:02.988409+00:00
-- url     : https://prove2.me/submissions/f64bf5fb-3275-42c3-9452-30e40dddb398

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_7b.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRespectsFiltrationStatement
import Definitions.hex_91.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrameStatement
import Definitions.hex_d1.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycleStatement
import Definitions.hex_ef.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelationStatement
import Definitions.hex_ec.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndexZeroForallOfExtend
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGrInd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {j d : ℕ} {α : Type*}
namespace GlobalTheory.CompanionTheory.LocGrInd
theorem _root_.solution (xs : Idx (j + 1) d → α) (xz : Idx j d → α) : ∃ x : Idx (j + 1) (d + 1) → α, x ∘ idxS = xs ∧ x ∘ idxZ = xz := by
  let e := Equiv.ofBijective _ (idx_bij (j := j) (d := d))
  refine ⟨fun I => Sum.elim xs xz (e.symm I), funext fun I => ?_, funext fun I => ?_⟩
  · have : e.symm (idxS I) = Sum.inl I := e.symm_apply_apply (Sum.inl I)
    simp only [Function.comp, this, Sum.elim_inl]
  · have : e.symm (idxZ I) = Sum.inr I := e.symm_apply_apply (Sum.inr I)
    simp only [Function.comp, this, Sum.elim_inr]
end GlobalTheory.CompanionTheory.LocGrInd
