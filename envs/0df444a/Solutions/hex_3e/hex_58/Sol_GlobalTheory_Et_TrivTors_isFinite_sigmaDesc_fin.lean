-- Prove2me | solution 1 for GlobalTheory.Et.TrivTors.isFinite_sigmaDesc_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:53:44.440474+00:00
-- url     : https://prove2.me/submissions/39c174eb-7fd7-4f6a-8fdd-08a6cdb66a66

import Mathlib
import Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero
import Definitions.hex_45.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleSurjectiveProj
import Theorems.hex_93.hex_1f.Thm_GlobalTheory_Et_TrivTors_sigmaFinSuccIso_hom_desc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.Et.TrivTors
noncomputable section
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.TrivTors
namespace GlobalTheory.Et.TrivTors
theorem _root_.solution (V : Scheme.{0}) : ∀ k : ℕ, IsFinite (Sigma.desc fun _ : Fin k => 𝟙 V)
  | 0 => by
    have : IsEmpty (∐ fun _ : Fin 0 => V : Scheme.{0}) := by
      refine ⟨fun x => ?_⟩
      obtain ⟨i, _, _⟩ := (sigmaOpenCover fun _ : Fin 0 => V).exists_eq x
      exact i.elim0
    infer_instance
  | k + 1 => by
    have := solution V k
    rw [← sigmaFinSuccIso_hom_desc]
    infer_instance
end GlobalTheory.Et.TrivTors
