-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.SurvivalToLeUntopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T16:34:30.194158+00:00
-- url     : https://prove2.me/submissions/ba7ccfe0-8ef1-40bf-becd-aca80172005c

import Mathlib
set_option autoImplicit false
open Set MeasureTheory

theorem solution (l : WithTop NNReal) (s : NNReal) (h : (s : WithTop NNReal) < l) (hne : l ≠ ⊤) :
    (s ≤ l.untopD 0) ∧
    (((l.untopD 0 - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) = l) ∧
    ((l.untopD 0 - s : NNReal) ≤ l.untopD 0 ∧ 0 ≤ l.untopD 0 - s) ∧
    ((s : WithTop NNReal) ≤ l ∧ ((l.untopD 0 - s : NNReal) : WithTop NNReal) ≤ l) := by
  have hfin : ∃ r : NNReal, (r : WithTop NNReal) = l := WithTop.ne_top_iff_exists.mp hne
  obtain ⟨r, hr⟩ := hfin
  subst hr
  have hlt : (s : WithTop NNReal) < (r : WithTop NNReal) := h
  have hs_le_r : s ≤ r := (WithTop.coe_lt_coe.mp hlt).le
  have huntop : ((r : WithTop NNReal).untopD 0) = r := WithTop.untopD_coe 0 r
  have hbase : s ≤ ((r : WithTop NNReal).untopD 0) := by
    rw [huntop]
    exact hs_le_r
  have hadd : (r - s) + s = r := tsub_add_cancel_of_le hs_le_r
  have hstep : ((r - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) =
      ((((r - s) + s : NNReal)) : WithTop NNReal) := by
    rw [WithTop.coe_add]
  have hcoe : ((r - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) =
      (r : WithTop NNReal) := by
    rw [hstep, hadd]
  have hle1 : r - s ≤ r := tsub_le_self
  have hnn : 0 ≤ r - s := bot_le
  have hbnd : (((r : WithTop NNReal).untopD 0) - s ≤ ((r : WithTop NNReal).untopD 0) ∧
      0 ≤ ((r : WithTop NNReal).untopD 0) - s) := by
    rw [huntop]
    exact ⟨hle1, hnn⟩
  have hmono1 : (s : WithTop NNReal) ≤ (r : WithTop NNReal) :=
    WithTop.coe_le_coe.mpr hs_le_r
  have hmono2 : ((r - s : NNReal) : WithTop NNReal) ≤ (r : WithTop NNReal) :=
    WithTop.coe_le_coe.mpr hle1
  have heq : ((((r : WithTop NNReal).untopD 0) - s : NNReal) : WithTop NNReal) +
      (s : WithTop NNReal) = (r : WithTop NNReal) := by
    rw [huntop]
    exact hcoe
  exact ⟨hbase, heq, hbnd, hmono1, hmono2⟩
