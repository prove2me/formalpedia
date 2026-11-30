-- Prove2me | solution 1 for GlobalTheory.UnRepCheck.suppSplit_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:20.857053+00:00
-- url     : https://prove2.me/submissions/39f53bdf-1d87-4976-94e0-6237d1598f5a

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
theorem _root_.solution (c : E ≃ₐ[F] E) {n : ℕ} {h : Matrix (Fin n) (Fin n) (RA F E)} (hh : SuppSplit c 0 h) :
    h = 1 := by
  obtain ⟨e, -, -, he, h1⟩ := hh
  have : e = 0 := by
    ext v : 1
    by_contra hv
    exact (he v hv).2 (by simp)
  rw [this] at h1
  exact sub_eq_zero.1 (by simpa using h1.symm)
end GlobalTheory.UnRepCheck
