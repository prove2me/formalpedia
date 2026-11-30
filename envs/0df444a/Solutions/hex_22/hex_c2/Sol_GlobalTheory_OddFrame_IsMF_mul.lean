-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsMF.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:34.066808+00:00
-- url     : https://prove2.me/submissions/0e2a9b2d-94f5-4b29-bf8c-e1592ad00da3

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe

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
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {k l m : ℤ} {f g : ℍ → ℂ} (hf : IsMF Γ k f) (hg : IsMF Γ l g)
    (hm : m = k + l) : IsMF Γ m (f * g) := by
  subst hm
  refine ⟨fun γ hγ => ?_, hf.2.1.mul hg.2.1, fun x => ?_⟩
  · rw [ModularForm.mul_slash_SL2, hf.1 γ hγ, hg.1 γ hγ]
  · rw [ModularForm.mul_slash_SL2]
    exact (hf.2.2 x).mul (hg.2.2 x)
end IsMF
end GlobalTheory.OddFrame
