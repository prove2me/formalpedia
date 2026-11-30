-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsMF.neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:38:16.109241+00:00
-- url     : https://prove2.me/submissions/057092be-3b89-442c-baaf-3d931cd990a9

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Theorems.hex_46.hex_50.Thm_GlobalTheory_OddFrame_IsMF_smul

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
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} (hf : IsMF Γ k f) : IsMF Γ k (-f) := by
  have h := hf.smul (-1)
  rwa [neg_one_smul] at h
end IsMF
end GlobalTheory.OddFrame
