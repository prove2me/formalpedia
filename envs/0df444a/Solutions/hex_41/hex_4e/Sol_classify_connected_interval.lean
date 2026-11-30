-- Prove2me | solution 1 for classify_connected_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:29:08.279361+00:00
-- url     : https://prove2.me/submissions/1b4018e4-f3ae-4f73-b259-29e170f934a7

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_e7.hex_81.Thm_classify_intervals

set_option autoImplicit true
open Function
open Set
theorem _root_.solution (U : Set Real) (hu : IsOpen U) (hc : IsConnected U) :
  (∃ x y, (Set.Ioo x y = U)) ∨
  (∃ (x : Real), (U = Set.Iio x)) ∨
  (∃ (x : Real), (Set.Ioi x = U)) ∨
  (U = univ) := by
    have hpc : IsPreconnected U := by exact IsConnected.isPreconnected hc
    have hi := classify_intervals U hu hpc
    have ho : ¬ (U = ∅) := by
      by_contra hn
      rw [hn] at hc
      have he : (∅ : Set Real).Nonempty := IsConnected.nonempty hc
      exact Set.not_nonempty_empty he
    rcases hi with (h|h|h|h|h)
    left ; assumption
    right ; left ; assumption
    right ; right ; left ; assumption
    right ; right ; right ; assumption
    exfalso
    exact ho h
