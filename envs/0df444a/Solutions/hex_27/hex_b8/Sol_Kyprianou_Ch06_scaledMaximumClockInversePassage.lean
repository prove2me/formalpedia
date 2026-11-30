-- Prove2me | solution 1 for Kyprianou.Ch06.scaledMaximumClockInversePassage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:05:29.488945+00:00
-- url     : https://prove2.me/submissions/ac2342fe-569c-4dba-8419-ab0fb64e4dfa

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.Tactic.Linarith
open Set MeasureTheory Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- A clock proportional to the running maximum has the corresponding scaled first passage inverse. -/
theorem solution {Omega : Type} (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (c : ℝ) (hc : 0 < c)
    (h0 : X 0 w = 0)
    (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hL : ∀ t, (L t w : ℝ) = c * runningMaximum X t w)
    (s : NNReal) :
    inverseLocalTime L s w = firstEntranceTime X 0 (Ioi ((s:ℝ)/c)) w := by
  unfold inverseLocalTime firstEntranceTime
  simp only [zero_add,mem_Ioi]
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    have hx : (s:ℝ)/c < X t w := ht.2
    have hm : X t w ≤ runningMaximum X t w :=
      le_csSup (hb t) ⟨t,⟨zero_le,le_rfl⟩,rfl⟩
    apply sInf_le
    refine ⟨t,?_,rfl⟩
    apply NNReal.coe_lt_coe.mp
    rw [hL]
    rw [mul_comm c]
    exact (div_lt_iff₀ hc).mp (hx.trans_le hm)
  · apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    have ht' : (s:ℝ) < c * runningMaximum X t w := by
      rw [← hL]
      exact NNReal.coe_lt_coe.mpr ht
    have hsup : (s:ℝ)/c < runningMaximum X t w := (div_lt_iff₀ hc).mpr (by linarith)
    obtain ⟨_,⟨u,hu,rfl⟩,hxu⟩ := (lt_csSup_iff (hb t)
      ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩).mp hsup
    have hu0 : 0 < u := by
      by_contra! hn
      have he : u = 0 := le_antisymm hn zero_le
      change (s:ℝ)/c < X u w at hxu
      rw [he,h0] at hxu
      exact (not_lt_of_ge (div_nonneg s.coe_nonneg hc.le)) hxu
    exact (sInf_le (show (u:WithTop NNReal) ∈
      (fun v : NNReal => (v:WithTop NNReal)) '' {v | 0 < v ∧ (s:ℝ)/c < X v w}
      from ⟨u,⟨hu0,hxu⟩,rfl⟩)).trans (WithTop.coe_le_coe.mpr hu.2)
