-- Prove2me | solution 1 for GlobalTheory.Amp.RConj.inv_upper_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:37:46.558185+00:00
-- url     : https://prove2.me/submissions/d9d2646b-4699-4c8c-a685-1e0691b31b1e

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
import Theorems.hex_ff.hex_16.Thm_GlobalTheory_Amp_RConj_inv_upper_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
namespace GlobalTheory.Amp.RConj
theorem _root_.solution (x y : UT r → ℂ) (n : ℕ)
    (hxy : ∀ a b : Fin r, a < b → b.val - a.val < n → upper x a b = upper y a b) :
    ∀ (m : ℕ) (a b : Fin r), a < b → b.val - a.val ≤ m → b.val - a.val ≤ n →
      -(upper x)⁻¹ a b - upper x a b = -(upper y)⁻¹ a b - upper y a b := by
  intro m
  induction m with
  | zero =>
    intro a b hab hm _
    have : a.val < b.val := hab
    omega
  | succ m ih =>
    intro a b hab hm hn
    rw [inv_upper_lt x hab, inv_upper_lt y hab]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : a < c ∧ c < b
    · rw [if_pos hc, if_pos hc]
      have hac' : a.val < c.val := hc.1
      have hcb' : c.val < b.val := hc.2
      have e1 : upper x a c = upper y a c := hxy a c hc.1 (by omega)
      have e2 : upper x c b = upper y c b := hxy c b hc.2 (by omega)
      have e3 := ih c b hc.2 (by omega) (by omega)
      have e4 : (upper x)⁻¹ c b = (upper y)⁻¹ c b := by
        rw [e2] at e3
        linear_combination -e3
      rw [e1, e4]
    · rw [if_neg hc, if_neg hc]
end GlobalTheory.Amp.RConj
