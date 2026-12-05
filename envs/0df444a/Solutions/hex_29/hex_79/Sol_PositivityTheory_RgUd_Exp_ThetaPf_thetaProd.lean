-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.ThetaPf.thetaProd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:23:16.121851+00:00
-- url     : https://prove2.me/submissions/3b085cf4-8636-4d6c-b3de-b20074f44537

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_aa.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanContragredient
import Definitions.hex_81.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ThetaProducts_ThetaProd
import Theorems.hex_7d.hex_ee.Thm_GlobalTheory_CompanionTheory_BZSegComm_nonempty_extTensor_swap
import Theorems.hex_f1.hex_ab.Thm_P2M_GlobalTheory_CompanionTheory_BZSegComm_ind__swap_equiv_comp_invT_86f50f801e7e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.ThetaPf
open GlobalTheory.CompanionTheory.BZSegComm GlobalTheory.CompanionTheory.ThetaW
theorem solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    PositivityTheory.RgUd.Exp.ThetaProd k := by
  intro r t V W _ _ _ _ A B _ _
  obtain ⟨κ⟩ := ind₂_swap_equiv_comp_invT (k := k) (stdSum (rfl : r + t = r + t)) (stdSum (add_comm t r))
    (extTensor A B)
  obtain ⟨τ⟩ := nonempty_extTensor_swap (k := k) A B
  exact ⟨(compInvTEquiv (prod₂ A B)).symm.trans (κ.symm.trans
    (ind₂Equiv _ (τ.trans (extTensorCongr (compInvTEquiv B) (compInvTEquiv A)))))⟩
