-- Prove2me | solution 1 for GlobalTheory.UnRepCheck.suppSplit_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:16.471309+00:00
-- url     : https://prove2.me/submissions/bd45c5bf-272c-4ce7-ac8c-29f570643af4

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
theorem _root_.solution (c : E ≃ₐ[F] E) {n N : ℕ} {h : GL (Fin n) (RA F E)} (hh : SuppSplit c N h.1) :
    SuppSplit c N (h⁻¹).1 := by
  obtain ⟨e, ee, fe, he, h1⟩ := hh
  refine ⟨e, ee, fe, he, ?_⟩
  have : (h⁻¹).1 - 1 = -((h.1 - 1) * (h⁻¹).1) := by rw [sub_mul, h.mul_inv, one_mul, neg_sub]
  rw [this, smul_neg, ← smul_mul_assoc, h1]
end GlobalTheory.UnRepCheck
