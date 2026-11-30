-- Prove2me | solution 1 for GlobalTheory.UnRepCheck.congAtA_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:25.20345+00:00
-- url     : https://prove2.me/submissions/f0e7abe1-8a70-42d2-a2f7-4306b76c4ee4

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
theorem _root_.solution {n N D : ℕ} (k : Matrix (Fin n) (Fin n) (RA F E)) :
    CongAtA F (⊥ : Submodule (𝓞 E) (Fin n → E)) N D k := by
  refine ⟨1, by simp, fun z hz => ⟨0, zero_mem _, ?_⟩⟩
  have : hat F ((⊥ : Submodule (𝓞 E) (Fin n → E)) : Set (Fin n → E)) ≤ ⊥ := by
    rw [hat, AddSubgroup.closure_le]
    rintro _ ⟨a, -, x, hx, rfl⟩
    have : x = 0 := by simpa using hx
    subst this; funext i; simp
  have hz0 : z = 0 := this hz
  simp [hz0]
end GlobalTheory.UnRepCheck
