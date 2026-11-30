-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pair_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:07:25.985135+00:00
-- url     : https://prove2.me/submissions/be7ec510-2489-4c09-8ec8-601ab9b915df

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Theorems.hex_4c.hex_51.Thm_Formalism_MainNotions_ColumnSystems_Pf_strip_tail
import Theorems.hex_c1.hex_fb.Thm_Formalism_MainNotions_ColumnSystems_Pf_finPos_eq
import Theorems.hex_4f.hex_39.Thm_Formalism_MainNotions_ColumnSystems_Pf_kLetters_deg_even
import Theorems.hex_9f.hex_8a.Thm_Formalism_MainNotions_ColumnSystems_Pf_kLetters_deg_odd
import Theorems.hex_fe.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_v4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {s r : ℕ} {A : ℕ} {Ai Ci : Fin s → ℕ} {mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ}
    (h : IsChain (kLetters A Ai Ci) mu) (i : Fin s) :
    Strip (fun t : Fin r => mu ⟨2 * i.val + 2, by omega⟩ t.succ) (fun t : Fin r => mu ⟨2 * i.val + 1, by omega⟩ t.succ)
        (pairW mu i.val).toNat ∧
      Strip (fun t : Fin r => mu ⟨2 * i.val + 2, by omega⟩ t.succ) (fun t : Fin r => mu ⟨2 * i.val + 3, by omega⟩ t.succ)
        (Ci i - (pairSg mu Ai i).toNat) ∧
      0 ≤ pairW mu i.val ∧ pairW mu i.val ≤ Ai i ∧ 0 ≤ pairSg mu Ai i ∧ pairSg mu Ai i ≤ Ci i ∧
      (∀ t : Fin r, t.val = 0 → mu ⟨2 * i.val + 2, by omega⟩ t.succ ≤ pairC mu i.val) ∧
      (∀ t : Fin r, t.val = 0 → mu ⟨2 * i.val + 2, by omega⟩ t.succ ≤ pairC mu (i.val + 1)) := by
  have hi := i.2
  have hV : Strip (mu ⟨2 * i.val + 2, by omega⟩) (mu ⟨2 * i.val + 1, by omega⟩) (Ai i) := by
    have := h.2 ⟨2 * i.val + 1, by omega⟩
    rw [if_pos (show (kLetters A Ai Ci).vec ⟨2 * i.val + 1, by omega⟩ = true from
      decide_eq_true (Or.inr (by show (2 * i.val + 1) % 2 = 1; omega))), kLetters_deg_odd] at this
    exact this
  have hC : Strip (mu ⟨2 * i.val + 2, by omega⟩) (mu ⟨2 * i.val + 3, by omega⟩) (Ci i) := by
    have := h.2 ⟨2 * i.val + 2, by omega⟩
    rw [if_neg (show ¬ (kLetters A Ai Ci).vec ⟨2 * i.val + 2, by omega⟩ = true from by
      intro hh
      rcases of_decide_eq_true hh with h1 | h1
      · have : 2 * i.val + 2 = 0 := h1
        omega
      · have : (2 * i.val + 2) % 2 = 1 := h1
        omega), kLetters_deg_even] at this
    exact this
  obtain ⟨v1, v2, v3, v4, v5⟩ := strip_tail hV
  obtain ⟨c1, c2, c3, c4, c5⟩ := strip_tail hC
  have eW : pairW mu i.val = ∑ t : Fin r, mu ⟨2 * i.val + 2, by omega⟩ t.succ -
      ∑ t : Fin r, mu ⟨2 * i.val + 1, by omega⟩ t.succ := by
    unfold pairW pairTail
    rw [finPos_eq (2 * s + 1) (2 * i.val + 2) (by omega), finPos_eq (2 * s + 1) (2 * i.val + 1) (by omega)]
  have eC0 : pairC mu i.val = mu ⟨2 * i.val + 1, by omega⟩ 0 := by
    unfold pairC
    rw [finPos_eq (2 * s + 1) (2 * i.val + 1) (by omega)]
  have eC1 : pairC mu (i.val + 1) = mu ⟨2 * i.val + 3, by omega⟩ 0 := by
    unfold pairC
    rw [finPos_eq (2 * s + 1) (2 * (i.val + 1) + 1) (by omega)]
    rfl
  have eS : pairSg mu Ai i = mu ⟨2 * i.val + 2, by omega⟩ 0 - mu ⟨2 * i.val + 3, by omega⟩ 0 := by
    unfold pairSg pairO
    rw [eW, eC0, eC1]
    linarith
  have hS0 : 0 ≤ pairSg mu Ai i := by rw [eS]; linarith
  have hSC : pairSg mu Ai i ≤ Ci i := by rw [eS]; linarith
  refine ⟨by rw [eW]; exact v1, ?_, by rw [eW]; exact v2, by rw [eW]; linarith, hS0, hSC,
    fun t ht => by rw [eC0]; exact v5 t ht, fun t ht => by rw [eC1]; exact c5 t ht⟩
  have e : Ci i - (pairSg mu Ai i).toNat = (∑ t : Fin r, mu ⟨2 * i.val + 2, by omega⟩ t.succ -
      ∑ t : Fin r, mu ⟨2 * i.val + 3, by omega⟩ t.succ).toNat := by
    have := Int.toNat_of_nonneg hS0
    have := Int.toNat_of_nonneg c2
    rw [eS] at *
    omega
  rw [e]
  exact c1
end Formalism.MainNotions.ColumnSystems.Pf
