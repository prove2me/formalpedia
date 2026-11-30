-- Prove2me | solution 1 for GlobalTheory.ColFilt.mem_van_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:13:42.350346+00:00
-- url     : https://prove2.me/submissions/cfd54a12-6295-412a-908d-70d9653266c6

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Theorems.hex_19.hex_bf.Thm_GlobalTheory_ColFilt_restr_v

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : CochainComplex C ℤ} {Col : ℤ → CochainComplex C ℤ} (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t))
  (I : CochainComplex C ℤ)
variable {ι}
namespace GlobalTheory.ColFilt
theorem _root_.solution {p n : ℤ} (α : Cochain K I n) :
    α ∈ van ι I p n ↔ ∀ c, p < c → restr ι I c n (n + c) rfl α = 0 := by
  constructor
  · intro hα c hc
    ext k q hq
    exact hα c k _ _ _ _ hc
  · intro hα c k t h q hq hc
    rw [← restr_v ι I c n (n + c) rfl α k t q h (by omega) hq, hα c hc, Cochain.zero_v]
end GlobalTheory.ColFilt
