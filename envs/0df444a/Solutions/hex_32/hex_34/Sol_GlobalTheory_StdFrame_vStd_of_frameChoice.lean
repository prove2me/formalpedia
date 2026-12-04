-- Prove2me | solution 1 for GlobalTheory.StdFrame.vStd_of_frameChoice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:35:57.723337+00:00
-- url     : https://prove2.me/submissions/80e3e147-5b9c-47a2-acc9-e23c0a88ab07

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_StdFrame_OrthFrame_gram_eq
import Theorems.hex_e9.hex_f6.Thm_GlobalTheory_StdFrame_OrthFrame_mem_iff
import Theorems.hex_7d.hex_0c.Thm_GlobalTheory_StdFrame_vStd_iff_gram_and_lattice
import Theorems.hex_95.hex_fd.Thm_Formalism_L2_Pj_FJ_gram_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_16.hex_98.Thm_Formalism_L2_Pj_gram_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdFrame
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR
  Formalism.IndefR.Links Formalism.IndefR.FWT
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.StdFrame
theorem _root_.solution : ∀ (D : D7) (i : Fin D.R.m), FrameChoice D i → VStd D i := by
  intro D i h
  refine (vStd_iff_gram_and_lattice D i).2 ⟨h.gram_eq, ?_⟩
  ext x
  rw [SetLike.mem_coe, Submodule.mem_pi]
  exact (h.mem_iff x).trans ⟨fun k a _ => k a, fun k a => k a trivial⟩
end GlobalTheory.StdFrame
