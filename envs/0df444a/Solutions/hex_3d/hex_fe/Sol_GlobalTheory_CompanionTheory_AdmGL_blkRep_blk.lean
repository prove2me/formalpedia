-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdmGL.blkRep_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:02:31.408523+00:00
-- url     : https://prove2.me/submissions/209765c6-726d-4ed3-82bc-8a8300d10568

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_92.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfLinearReductive
import Definitions.hex_7c.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleUnitaryIrreducibleRep
import Definitions.hex_2a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaOfLinearReductive
import Definitions.hex_b7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlkConjTranspose
import Definitions.hex_ff.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSetOfDetLineEqZero
import Definitions.hex_a2.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalIsoPartOfSimple
import Definitions.hex_b4.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryKTypeFinite
import Theorems.hex_c7.hex_e4.Thm_GlobalTheory_CompanionTheory_AdmGL_toGL_coe
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_df.hex_61.Thm_GlobalTheory_CompanionTheory_AdmGL_unblk_blk
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_CompanionTheory_ClosedSubgroupUnits_unblk_blk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.AdmGL.unblk_blk



set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmGL
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.CompanionTheory.AdmGL
theorem _root_.solution (e : Fin a × ι ≃ Fin n) (σ : GL (Fin a) (ι → ℂ) →* (H →L[ℂ] H)) (u : GL (Fin a) (ι → ℂ)) :
    blkRep e σ (blk e (u : Matrix (Fin a) (Fin a) (ι → ℂ))) = σ u := by
  rw [blkRep, unblk_blk, toGL_coe]
end GlobalTheory.CompanionTheory.AdmGL
