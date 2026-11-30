-- Prove2me | solution 1 for GlobalTheory.ColFilt.IsColumns.isFilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:19:45.097361+00:00
-- url     : https://prove2.me/submissions/86f1777f-6f6a-4b9f-a313-cea904bb9a05

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Theorems.hex_19.hex_bf.Thm_GlobalTheory_ColFilt_restr_v
import Theorems.hex_96.hex_5c.Thm_P2M_GlobalTheory_ColFilt_IsColumns_____c79e22e11784
import Theorems.hex_0c.hex_a7.Thm_GlobalTheory_ColFilt_mem_van_iff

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
namespace IsColumns
theorem _root_.solution (hK : IsColumns K Col ι) [I.IsStrictlyGE 0] :
    IsFilt (dC K I) (fun p => dC (Col p) I) (van ι I) (restr ι I) where
  dd n m k x := δ_δ _ _ _ _
  dF p n m h α hα := by
    rw [mem_van_iff]
    intro c hc
    change restr ι I c m (m + c) rfl (δ n m α) = 0
    rw [hK.ι_δ I rfl rfl h hc.le hα, (mem_van_iff I α).1 hα c hc, δ_zero]
  rd p n m n' m' hn hm h α hα := hK.ι_δ I hn hm h le_rfl hα
  mono p q n hpq α hα c k t h s hs hc := hα c k t h s hs (by omega)
  ker p n m h α hα := by
    subst h
    rw [mem_van_iff] at hα ⊢
    refine ⟨fun h0 c hc => ?_, fun h0 => h0 p (by omega)⟩
    by_cases hcp : c = p
    · subst hcp; exact h0
    · exact hα c (by omega)
  surj p n m h y := by
    choose f hf hf' using fun t q (hq : t + n = q) => hK.desc p (t - p) t (by omega) (y.v (t - p) q (by omega))
    refine ⟨Cochain.mk f, fun c k t ht q hq hc => hf' t q hq c k ht (by omega), ?_⟩
    ext k q hq
    obtain ⟨t, rfl⟩ : ∃ t, k = t - p := ⟨k + p, by omega⟩
    rw [restr_v ι I p n m h _ (t - p) t q (by omega) hq (by omega)]
    exact hf t q _
  top n α c k t h q hq hc := (hK.isZero c k (Or.inl hc)).eq_of_src _ _
  bot n := by
    refine ⟨-n - 1, fun α hα => ?_⟩
    ext t q hq
    refine hK.ext t _ fun p k h => ?_
    by_cases hp : -n - 1 < p
    · exact hα p k t h q hq hp
    · by_cases hk : 0 < k
      · exact (hK.isZero p k (Or.inr hk)).eq_of_src _ _
      · exact (I.isZero_of_isStrictlyGE 0 q (by omega)).eq_of_tgt _ _
end IsColumns
end GlobalTheory.ColFilt
