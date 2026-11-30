-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.leftInverseClockTranslationAtAttainedLevelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:17:25.280982+00:00
-- url     : https://prove2.me/submissions/36e4d324-e192-4a6e-8892-c22405052e65

import Mathlib
import Theorems.hex_b7.hex_5f.Thm_Kyprianou_Ch06_Bridges_inverseClockTranslationAtAttainedLevelV2
open Set Filter Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

theorem solution {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (T s u : NNReal) (hm : Monotone (fun t => L t w))
    (hT : L T w = s) (hu : 0 < u) :
    excursionInverseClockLeftV2 L (s+u) w =
      (T : WithTop NNReal) + excursionInverseClockLeftV2
        (fun t z => L (T+t) z - L T z) u w := by
  let K : NNReal → Omega → NNReal := fun t z => L (T+t) z - L T z
  let R (v : NNReal) := excursionInverseClockV2 L v w
  let S (v : NNReal) := excursionInverseClockV2 K v w
  have hR : Monotone R := by
    intro a b hab
    apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact sInf_le ⟨t,hab.trans_lt ht,rfl⟩
  have htr (v : NNReal) : R (s+v) = (T : WithTop NNReal) + S v :=
    Bridges.inverseClockTranslationAtAttainedLevelV2 L w T s v hm hT
  have hs : s+u ≠ 0 := ne_of_gt (lt_of_lt_of_le hu (by rw [add_comm]; exact le_self_add))
  rw [excursionInverseClockLeftV2,if_neg hs,excursionInverseClockLeftV2,if_neg hu.ne']
  change sSup (R '' {v | v < s+u}) =
    (T : WithTop NNReal) + sSup (S '' {v | v < u})
  let A := sSup (R '' {v | v < s+u})
  let B := sSup (S '' {v | v < u})
  have hS0 : S 0 ≤ B := le_sSup ⟨0,hu,rfl⟩
  have hbase : (T : WithTop NNReal) + S 0 ≤ A := by
    rw [← htr,add_zero]
    exact le_sSup ⟨s,lt_add_of_pos_right _ hu,rfl⟩
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨v,hv,rfl⟩
    by_cases hvs : v ≤ s
    · calc
        R v ≤ R s := hR hvs
        _ = (T : WithTop NNReal) + S 0 := by simpa using htr 0
        _ ≤ _ := add_le_add_right hS0 _
    · have hle : s ≤ v := le_of_not_ge hvs
      have hv' : v-s < u := by
        apply (tsub_lt_iff_right hle).mpr
        simpa [add_comm] using hv
      calc
        R v = R (s+(v-s)) := by rw [add_comm s,tsub_add_cancel_of_le hle]
        _ = _ + S (v-s) := htr _
        _ ≤ _ := add_le_add_right (show S (v-s) ≤ B from le_sSup ⟨v-s,hv',rfl⟩) _
  · change (T : WithTop NNReal)+B ≤ A
    by_cases hA : A = ⊤
    · rw [hA]; exact le_top
    · obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hA
      have hTa : T ≤ a := by
        apply WithTop.coe_le_coe.mp
        rw [ha]
        exact le_self_add.trans hbase
      have hB : B ≤ ((a-T : NNReal) : WithTop NNReal) := by
        apply sSup_le
        rintro _ ⟨v,hv,rfl⟩
        have hb : (T : WithTop NNReal)+S v ≤ A := by
          rw [← htr]
          exact le_sSup ⟨s+v,(show s+v < s+u from add_lt_add_right (show v<u from hv) s),rfl⟩
        have hfin : S v ≠ ⊤ := by
          intro he
          rw [he,WithTop.add_top] at hb
          exact hA (top_le_iff.mp hb)
        obtain ⟨b,hb'⟩ := WithTop.ne_top_iff_exists.mp hfin
        rw [← hb',← ha,← WithTop.coe_add,WithTop.coe_le_coe] at hb
        rw [← hb',WithTop.coe_le_coe]
        exact (le_tsub_iff_left hTa).mpr (by simpa [add_comm] using hb)
      calc
        _ ≤ (T : WithTop NNReal)+((a-T : NNReal) : WithTop NNReal) :=
          add_le_add_right hB _
        _ = (a : WithTop NNReal) := by rw [← WithTop.coe_add,add_comm T,tsub_add_cancel_of_le hTa]
        _ = A := ha
