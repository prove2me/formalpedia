-- Prove2me | Definitions.hex_74.hex_48.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_ProdF
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_ProdF
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:59:41.881919+00:00
-- url     : https://prove2.me/theorems/74485a88-145e-575a-b827-0565bef43387
-- title:
--   Prod F
-- statement:
--   Definitions and structural lemmas for Prod F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LocalActionPowers/ProdF.lean

import Mathlib
import Definitions.hex_32.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpParabEqLevOpCt
import Theorems.hex_8c.hex_b9.Thm_GlobalTheory_IterationConvergence_iter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BCT
namespace PositivityTheory.Rg.BcB.F.FA.Abs
variable {Γ ι : Type} [Group Γ] [DecidableEq ι] {M : ι → Type} [∀ i, Group (M i)]
def prodF (p : ∀ i, Γ →* M i) (φ : ∀ i, M i → ℂ) (x : Γ) : ℂ := ∏ᶠ j, φ j (p j x)
def iter (e : ∀ i, M i →* Γ) (KH : ∀ i, Subgroup (M i)) (φ : ∀ i, M i → ℂ) (Ψ : Γ → ℂ) : List ι → Γ → ℂ
  | [] => Ψ
  | i :: l => fun y => hint (KH i) fun m => φ i m * iter e KH φ Ψ l (y * e i m)
def kerD (p : ∀ i, Γ →* M i) (D : Set ι) : Subgroup Γ := ⨅ j ∈ D, (p j).ker
end PositivityTheory.Rg.BcB.F.FA.Abs
end


