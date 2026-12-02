-- Prove2me | solution 1 for SquareMaximality.NormalizedHullPenalty.bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:04:09.48127+00:00
-- url     : https://prove2.me/submissions/5cee2655-4990-4bcf-a923-90df8c3456ee

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_77.hex_ca.Def_SquareMaximality_Constants
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Theorems.hex_ea.hex_3d.Thm_SquareMaximality_IsRectHull_connected_iff_translate_to_origin
import Theorems.hex_ba.hex_66.Thm_SquareMaximality_IsRectHull_tau_translate_to_origin
import Theorems.hex_05.hex_50.Thm_SquareMaximality_IsRectHull_translate_to_origin
import Theorems.hex_74.hex_ed.Thm_SquareMaximality_IsRectHull_vacancy_card_translate_to_origin


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
namespace NormalizedHullPenalty
theorem _root_.solution
    {κ : ℝ} (h : NormalizedHullPenalty κ)
    ⦃S : Finset Point⦄ ⦃a b : ℤ⦄ ⦃r s : ℕ⦄
    (hconn : (inducedGrid S).Connected) (hHull : IsRectHull S a b r s) :
    Real.log (tau S : ℝ) - Real.log (tauRect r s : ℝ)
      ≤ -κ * ((rectangle a b r s \ S).card : ℝ) := by
  have hconn0 := hHull.connected_iff_translate_to_origin.mp hconn
  have h0 := h hconn0 hHull.translate_to_origin
  rw [hHull.tau_translate_to_origin,
    hHull.vacancy_card_translate_to_origin] at h0
  exact h0
end NormalizedHullPenalty
end SquareMaximality
