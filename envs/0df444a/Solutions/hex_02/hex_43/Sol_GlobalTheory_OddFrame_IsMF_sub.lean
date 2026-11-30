-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsMF.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:46.767108+00:00
-- url     : https://prove2.me/submissions/0768d5f4-a4ab-4b9f-899e-7619f986aa27

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Theorems.hex_eb.hex_01.Thm_GlobalTheory_OddFrame_IsMF_add
import Theorems.hex_2e.hex_ee.Thm_GlobalTheory_OddFrame_IsMF_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
namespace IsMF
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f g : ℍ → ℂ} (hf : IsMF Γ k f) (hg : IsMF Γ k g) :
    IsMF Γ k (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
end IsMF
end GlobalTheory.OddFrame
