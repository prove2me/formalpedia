-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ResidualTopCaseV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T16:46:50.558358+00:00
-- url     : https://prove2.me/submissions/847838e8-fb28-416c-adef-4fd329e12c48

import Mathlib
set_option autoImplicit false
open Set MeasureTheory

theorem solution (l : WithTop NNReal) (s : NNReal) :
    (l = ⊤ → (if l = ⊤ then (⊤ : WithTop NNReal) else ((l.untopD 0 - s : NNReal) : WithTop NNReal)) = ⊤) ∧
    (∀ r : NNReal, l = (r : WithTop NNReal) →
      (if l = ⊤ then (⊤ : WithTop NNReal) else ((l.untopD 0 - s : NNReal) : WithTop NNReal)) =
        ((r - s : NNReal) : WithTop NNReal)) ∧
    (∀ r : NNReal, l = (r : WithTop NNReal) → s ≤ r →
      ((r - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) = (r : WithTop NNReal)) ∧
    (∀ r : NNReal, l = (r : WithTop NNReal) → s ≤ r → s ≤ r ∧ r - s ≤ r) := by
  have htop : l = ⊤ →
      (if l = ⊤ then (⊤ : WithTop NNReal) else ((l.untopD 0 - s : NNReal) : WithTop NNReal)) = ⊤ := by
    intro hl
    have hif : (if l = ⊤ then (⊤ : WithTop NNReal) else
        ((l.untopD 0 - s : NNReal) : WithTop NNReal)) = ⊤ := by
      rw [if_pos hl]
    exact hif
  have hfin : ∀ r : NNReal, l = (r : WithTop NNReal) →
      (if l = ⊤ then (⊤ : WithTop NNReal) else ((l.untopD 0 - s : NNReal) : WithTop NNReal)) =
        ((r - s : NNReal) : WithTop NNReal) := by
    intro r hr
    have hne : ¬ (l = ⊤) := by
      rw [hr]
      exact WithTop.coe_ne_top
    have hif : (if l = ⊤ then (⊤ : WithTop NNReal) else
        ((l.untopD 0 - s : NNReal) : WithTop NNReal)) =
        ((l.untopD 0 - s : NNReal) : WithTop NNReal) := if_neg hne
    rw [hif]
    have huntop : l.untopD 0 = r := by
      rw [hr]
      exact WithTop.untopD_coe 0 r
    rw [huntop]
  have hadd : ∀ r : NNReal, l = (r : WithTop NNReal) → s ≤ r →
      ((r - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) =
        (r : WithTop NNReal) := by
    intro r hr hs
    have hcan : (r - s) + s = r := tsub_add_cancel_of_le hs
    have hmap : ((r - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) =
        (((r - s) + s : NNReal) : WithTop NNReal) := by
      rw [WithTop.coe_add]
    rw [hmap, hcan]
  have hle : ∀ r : NNReal, l = (r : WithTop NNReal) → s ≤ r → s ≤ r ∧ r - s ≤ r := by
    intro r hr hs
    have h1 : s ≤ r := hs
    have h2 : r - s ≤ r := tsub_le_self
    have h3 : (0 : NNReal) ≤ r - s := bot_le
    exact ⟨h1, h2⟩
  exact ⟨htop, hfin, hadd, hle⟩
