-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgKeyTransfer.lop_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:54.117615+00:00
-- url     : https://prove2.me/submissions/ed301e33-63a8-48a5-b048-b34431842c72

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
import Theorems.hex_d6.hex_24.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_isOpen_omegaSet
import Theorems.hex_92.hex_fd.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_contDiffOn_vector_field_derivative

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKeyTransfer
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.Lap.LemK PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgKeyTransfer
theorem _root_.solution (Y : Matrix (Fin n) (Fin n) ℂ) {F : Matrix (Fin n) (Fin n) ℂ → ℂ} (hF : F ∈ OmF n) :
    lop Y F ∈ OmF n := by
  refine ⟨?_, fun z hz => if_neg hz⟩
  exact (contDiffOn_vector_field_derivative Y F _ isOpen_omegaSet hF.1).congr fun z hz => if_pos hz
end GlobalTheory.CompanionTheory.RgKeyTransfer
