-- Prove2me | solution 1 for GlobalTheory.UnRepCheck.congAtA_level_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:00.025613+00:00
-- url     : https://prove2.me/submissions/ddc682c7-5891-4c73-ae45-e1954b67fde5

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_TwoPrimesOfSplitPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnRepCheck
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField F]
namespace GlobalTheory.UnRepCheck
theorem _root_.solution {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (D : ℕ) (k : Matrix (Fin n) (Fin n) (RA F E)) :
    CongAtA F L 1 D k := ⟨0, by simp, fun _ _ => ⟨0, zero_mem _, by simp⟩⟩
end GlobalTheory.UnRepCheck
