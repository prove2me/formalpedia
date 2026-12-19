-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.Move2.pr_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T08:25:28.652501+00:00
-- url     : https://prove2.me/submissions/ffa3c2e5-d865-44c4-a743-ba472ab5bb24

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_6c.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_FirstPairExistence_ExistsPairFirst
import Theorems.hex_bc.hex_32.Thm_PositivityTheory_RgUd_Exp_Move2_pair_irr
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cc.hex_25.Thm_GlobalTheory_CompanionTheory_BZSegComm_prodIrr_swap_of_isIrreducible
import Theorems.hex_5e.hex_87.Thm_GlobalTheory_CompanionTheory_ReorderRev_prodIrr_swap_adj
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_58.hex_db.Thm_PositivityTheory_Tls2_BZGL_irreducibleAdmissibleGL_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Move2
open PositivityTheory.RgUd.Exp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1600000
namespace PositivityTheory.RgUd.Exp.Move2
theorem _root_.solution (hF : FactorIrr k) (hC : Comm2Irr k) {h : ℕ} (f : Fin h → IrrGL k) (i j : Fin h)
    (hij : (j : ℕ) = i + 1) : PR f (f ∘ Equiv.swap i j) := by
  refine ⟨(Equiv.sum_comp (Equiv.swap i j) (fun a => (f a).1)).symm, ?_⟩
  intro N hf hg hirr
  refine GlobalTheory.CompanionTheory.ReorderRev.prodIrr_swap_adj f i j hij ?_ hf hg
  intro q hq hq'
  have hp := pair_irr hF f i j hij hf hirr q hq
  have hp' := hC (f i) (f j) q hq hq' hp
  exact GlobalTheory.CompanionTheory.BZSegComm.prodIrr_swap_of_isIrreducible PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top
    ![f i, f j] ![f j, f i] rfl rfl hq hq' hp hp'
end PositivityTheory.RgUd.Exp.Move2
