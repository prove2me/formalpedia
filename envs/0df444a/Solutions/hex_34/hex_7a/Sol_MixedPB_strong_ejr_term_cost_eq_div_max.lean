-- Prove2me | solution 1 for MixedPB.strong_ejr_term_cost_eq_div_max
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:29:05.77252+00:00
-- url     : https://prove2.me/submissions/e3e827f3-bdf5-46f9-ab1b-5649b4cc97fe

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I) (hG : G.μ = I.cost)
    (N' : Finset (Fin n)) (p q : P)
    (hp : (N' ∩ supporters I p).Nonempty) (hq : (N' ∩ supporters I q).Nonempty) :
    strongEJRTerm I G N' p q =
      I.cost q / max ((N' ∩ supporters I q).card : ℝ) ((N' ∩ supporters I p).card : ℝ) := by
  unfold strongEJRTerm
  rw [hG]
  have cq := I.cost_pos q
  have cp := I.cost_pos p
  have kq : (0 : ℝ) < (N' ∩ supporters I q).card := by exact_mod_cast hq.card_pos
  have kp : (0 : ℝ) < (N' ∩ supporters I p).card := by exact_mod_cast hp.card_pos
  set a : ℝ := ((N' ∩ supporters I q).card : ℝ)
  set b : ℝ := ((N' ∩ supporters I p).card : ℝ)
  have e1 : I.cost q / (a * I.cost q) = 1 / a := by field_simp
  have e2 : I.cost p / (b * I.cost p) = 1 / b := by field_simp
  rw [e1, e2]
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, min_eq_right (one_div_le_one_div_of_le kq hab)]
    field_simp
  · rw [max_eq_left hab, min_eq_left (one_div_le_one_div_of_le kp hab)]
    field_simp
