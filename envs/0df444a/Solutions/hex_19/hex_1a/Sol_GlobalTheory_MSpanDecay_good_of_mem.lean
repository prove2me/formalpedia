-- Prove2me | solution 1 for GlobalTheory.MSpanDecay.good_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:56:37.356704+00:00
-- url     : https://prove2.me/submissions/57048537-d21d-41bd-9505-b3cd39737fb1

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WordAppendSingle
import Theorems.hex_d2.hex_28.Thm_GlobalTheory_MSpanDecay_Good_growth
import Theorems.hex_a7.hex_8e.Thm_GlobalTheory_Grow_UnifModGrowth_growth
import Theorems.hex_04.hex_16.Thm_GlobalTheory_ShortVecDecay_decays_of_mem
import Theorems.hex_f2.hex_76.Thm_GlobalTheory_ShortVecDecay_word_mem
import Theorems.hex_90.hex_18.Thm_GlobalTheory_SmVec_word_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.MSpanDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.MSpanDecay
theorem _root_.solution {π : CuspSub E a} (hπ : π.IsUnitary) {φ : Sm E a} (hφ : φ ∈ π.V) : Good φ.1 :=
  ⟨φ.2, fun l => ⟨GlobalTheory.ShortVecDecay.decays_of_mem hπ (GlobalTheory.ShortVecDecay.word_mem l hφ),
    (π.cusp _ (GlobalTheory.ShortVecDecay.word_mem l hφ)).1.growth⟩⟩
end GlobalTheory.MSpanDecay
