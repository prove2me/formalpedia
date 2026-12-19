-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSegComm.lUnlinkedComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T08:14:42.460686+00:00
-- url     : https://prove2.me/submissions/8af8a961-fcdc-4f05-ad89-d39d74752ae1

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_75.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerEquivUpperSwap
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
import Definitions.hex_7d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducible
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_d1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InvTransposeInvTranspose
import Definitions.hex_48.hex_f7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_GKLocal
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Theorems.hex_cc.hex_25.Thm_GlobalTheory_CompanionTheory_BZSegComm_prodIrr_swap_of_isIrreducible
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_90.hex_9b.Thm_GlobalTheory_SmGL_Segment_not_linked_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegComm
open Zc.Cos (invT)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZSegComm
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.Published.IrreducibleAdmissibleGL → GlobalTheory.BZSeg.LUnlinkedIrr k → GlobalTheory.BZSeg.LUnlinkedComm k := by
  intro k _ _ _ _ hA hI Δ Δ' x y N hd hd' hl hx hy
  have hl' : ¬ Δ'.Linked Δ := fun h => hl h.symm
  have hXi : (prodIrr ![x, y] hd).IsIrreducible := by
    refine hI 2 N ![Δ, Δ'] ![x, y] hd ?_ ?_
    · exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨Segment.not_linked_self _, hl⟩,
        Fin.forall_fin_two.2 ⟨hl', Segment.not_linked_self _⟩⟩
    · exact Fin.forall_fin_two.2 ⟨hx, hy⟩
  have hYi : (prodIrr ![y, x] hd').IsIrreducible := by
    refine hI 2 N ![Δ', Δ] ![y, x] hd' ?_ ?_
    · exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨Segment.not_linked_self _, hl'⟩,
        Fin.forall_fin_two.2 ⟨hl, Segment.not_linked_self _⟩⟩
    · exact Fin.forall_fin_two.2 ⟨hy, hx⟩
  exact prodIrr_swap_of_isIrreducible hA ![x, y] ![y, x] rfl rfl hd hd' hXi hYi
end GlobalTheory.CompanionTheory.BZSegComm
