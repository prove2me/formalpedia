-- Prove2me | solution 1 for PositivityTheory.Gud.Symm.Pf.segDual_segDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:48:22.761481+00:00
-- url     : https://prove2.me/submissions/c48d8fea-955c-4a81-9415-241608d7d00f

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentDualPrecedesIff
import Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutive
import Definitions.hex_3b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSegmentDualStatement
import Definitions.hex_8c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegmentRepresentation
import Definitions.hex_a5.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PSSeg
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_09.hex_88.Thm_GlobalTheory_CompanionTheory_DualCusp_dualCl_isCusp
import Theorems.hex_2f.hex_e0.Thm_GlobalTheory_CompanionTheory_SegDualPrec_first_segDual
import Theorems.hex_3f.hex_88.Thm_GlobalTheory_CompanionTheory_SegDualPrec_len_segDual
import Theorems.hex_53.hex_a5.Thm_GlobalTheory_CompanionTheory_ZcDual_dualCl_nu
import Theorems.hex_39.hex_6b.Thm_GlobalTheory_CompanionTheory_Zcore_dualCl_dualCl
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_56.hex_cb.Thm_GlobalTheory_SmGL_Segment_ext_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.Gud PositivityTheory.Gud.Symm PositivityTheory.Gud.Symm.Pf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Gud.Symm.Pf
theorem _root_.solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (Δ : Segment k) :
    Zc.segDual (Zc.segDual Δ) = Δ := by
  have hc : ∀ x : IrrGL k, x.IsCusp → (Zc.dualCl x).IsCusp :=
    fun x hx => (GlobalTheory.CompanionTheory.DualCusp.dualCl_isCusp hA x hx).1
  apply GlobalTheory.SmGL.Segment.ext_first
  · rw [GlobalTheory.CompanionTheory.SegDualPrec.first_segDual hc, GlobalTheory.CompanionTheory.SegDualPrec.first_segDual hc,
      GlobalTheory.CompanionTheory.SegDualPrec.len_segDual hc, GlobalTheory.CompanionTheory.ZcDual.dualCl_nu hA, GlobalTheory.CompanionTheory.Zcore.dualCl_dualCl hA,
      GlobalTheory.LocGL.IrrGL.nu_nu, neg_add_cancel, GlobalTheory.LocGL.IrrGL.nu_zero]
  · rw [GlobalTheory.CompanionTheory.SegDualPrec.len_segDual hc, GlobalTheory.CompanionTheory.SegDualPrec.len_segDual hc]
end PositivityTheory.Gud.Symm.Pf
