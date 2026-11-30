-- Prove2me | solution 1 for GlobalTheory.SkewTrace.exists_skew_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:30:09.060494+00:00
-- url     : https://prove2.me/submissions/e6d95a75-bac1-4e10-bede-310148262d6d

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
import Definitions.hex_70.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterion
import Theorems.hex_c8.hex_97.Thm_GlobalTheory_SkewTrace_conj_coe
import Theorems.hex_d5.hex_31.Thm_GlobalTheory_SkewTrace_conj_mem_Jd
import Theorems.hex_a1.hex_4c.Thm_GlobalTheory_SkewTrace_mul_mem_of_mem
import Theorems.hex_a0.hex_19.Thm_GlobalTheory_SkewTrace_fsub
import Theorems.hex_34.hex_eb.Thm_GlobalTheory_SkewTrace_mem_of_mul_mem
import Theorems.hex_da.hex_9d.Thm_GlobalTheory_SkewTrace_Jd_not_le
import Theorems.hex_28.hex_d6.Thm_GlobalTheory_IsoCols_exists_sub_bar_notMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SkewTrace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
local notation "cj" => IsCMField.complexConj E
namespace GlobalTheory.SkewTrace
theorem _root_.solution (H : Host E) {P : Ideal (𝓞 E)} (hP : P.IsMaximal) :
    ∃ z ∈ Jd E, cj z = -z ∧ z ∉ (P : FractionalIdeal (𝓞 E)⁰ E) * Jd E := by
  obtain ⟨w0, hw0, hw0P⟩ := Set.not_subset.1 (Jd_not_le (E := E) hP.ne_top)
  by_contra hno
  push_neg at hno
  have key : ∀ w ∈ Jd E, w - cj w ∈ (P : FractionalIdeal (𝓞 E)⁰ E) * Jd E := fun w hw =>
    hno _ (fsub hw (conj_mem_Jd H hw)) (by rw [map_sub, IsCMField.complexConj_apply_apply]; ring)
  obtain ⟨y, hy⟩ := GlobalTheory.IsoCols.exists_sub_bar_notMem H hP.ne_top
  have h1 := key _ (mul_mem_of_mem _ y hw0)
  have h2 := key _ hw0
  have e : ((y - H.bar y : 𝓞 E) : E) * w0 = ((y : E) * w0 - cj ((y : E) * w0)) - (H.bar y : E) * (w0 - cj w0) := by
    rw [map_mul, conj_coe H]; push_cast; ring
  have h3 : ((y - H.bar y : 𝓞 E) : E) * w0 ∈ (P : FractionalIdeal (𝓞 E)⁰ E) * Jd E := by
    rw [e]; exact fsub h1 (mul_mem_of_mem _ _ h2)
  exact hw0P (mem_of_mul_mem hP hy hw0 h3)
end GlobalTheory.SkewTrace
