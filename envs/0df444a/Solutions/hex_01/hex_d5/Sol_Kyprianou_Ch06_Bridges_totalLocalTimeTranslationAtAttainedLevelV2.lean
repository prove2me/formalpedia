-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.totalLocalTimeTranslationAtAttainedLevelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:28:41.957225+00:00
-- url     : https://prove2.me/submissions/1c30bf9d-3f37-4a1e-99ff-4ed9ad29067e

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Shifting at an attained level translates the extended total local time. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (T s : NNReal) (hm : Monotone (fun t => L t w))
    (hT : L T w = s) :
    totalLocalTimeV2 L w =
      (s:WithTop NNReal) + totalLocalTimeV2 (fun t z => L (T+t) z-L T z) w := by
  let K (r : NNReal) := L (T+r) w-L T w
  let U := totalLocalTimeV2 L w
  let V := totalLocalTimeV2 (fun t z => L (T+t) z-L T z) w
  have hU (r : NNReal) : (L r w:WithTop NNReal) ≤ U := le_iSup (fun t : NNReal => (L t w : WithTop NNReal)) r
  have hV (r : NNReal) : (K r:WithTop NNReal) ≤ V := le_iSup (fun t : NNReal => (K t : WithTop NNReal)) r
  have he (r : NNReal) : s+K r = L (T+r) w := by
    dsimp [K]
    rw [← hT,add_comm,tsub_add_cancel_of_le (hm le_self_add)]
  change U = (s:WithTop NNReal)+V
  apply le_antisymm
  · apply iSup_le
    intro r
    by_cases hr : r ≤ T
    · exact (WithTop.coe_le_coe.mpr ((hm hr).trans_eq hT)).trans le_self_add
    · have hr' : T ≤ r := le_of_not_ge hr
      have hs := he (r-T)
      rw [add_comm T,tsub_add_cancel_of_le hr'] at hs
      rw [← hs,WithTop.coe_add]
      exact add_le_add_right (hV _) _
  · by_cases htop : U = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp htop
      have hsb : s ≤ b := by
        have h := hU T
        rw [hT,← hb] at h
        exact WithTop.coe_le_coe.mp h
      have hvb : V ≤ ((b-s:NNReal):WithTop NNReal) := by
        apply iSup_le
        intro r
        apply WithTop.coe_le_coe.mpr
        apply tsub_le_iff_right.mpr
        have h := hU (T+r)
        rw [← hb,← he] at h
        have hh := WithTop.coe_le_coe.mp h
        rw [hT,tsub_add_cancel_of_le hsb]
        simpa only [he] using hh
      calc
        (s:WithTop NNReal)+V ≤ (s:WithTop NNReal)+((b-s:NNReal):WithTop NNReal) :=
          add_le_add_right hvb _
        _ = U := by rw [← WithTop.coe_add,add_comm,tsub_add_cancel_of_le hsb,hb]
