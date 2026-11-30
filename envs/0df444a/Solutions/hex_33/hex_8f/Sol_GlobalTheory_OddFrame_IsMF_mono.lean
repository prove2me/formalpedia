-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsMF.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:37:25.662344+00:00
-- url     : https://prove2.me/submissions/1eb83233-209e-471c-a9e5-2d9cb82b99b9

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
theorem _root_.solution {Γ Γ' : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ} (h : IsMF Γ k f) (hle : Γ' ≤ Γ) :
    IsMF Γ' k f := ⟨fun γ hγ => h.1 γ (hle hγ), h.2.1, h.2.2⟩
end IsMF
end GlobalTheory.OddFrame
