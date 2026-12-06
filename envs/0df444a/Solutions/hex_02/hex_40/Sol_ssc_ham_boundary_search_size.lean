-- Prove2me | solution 1 for ssc_ham_boundary_search_size
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:13.497427+00:00
-- url     : https://prove2.me/submissions/bac5f317-5961-45ac-8538-458b6392f835

import Definitions.hex_31.hex_0d.Def_SscHamDecision

open Ssc Ssc.HamCuts

theorem solution {m n : ℕ} (src dst : Fin m → Fin n) (S : Finset (Fin m)) :
    let U := terminals src dst S
    let c := ((Finset.univ : Finset (Fin m)).powersetCard S.card).card
    Fintype.card (U→U) * c ≤ (2*S.card)^(2*S.card) * m.choose S.card := by
  dsimp only
  have cells : (terminals src dst S).card ≤ 2*S.card := by
    have cover := Finset.card_union_le (S.image src) (S.image dst)
    have a := (Finset.card_image_le : (S.image src).card≤S.card)
    have b := (Finset.card_image_le : (S.image dst).card≤S.card)
    unfold terminals; omega
  rw [Fintype.card_fun,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  apply Nat.mul_le_mul_right
  rcases Nat.eq_zero_or_pos S.card with z | pos
  · simp [z,show (terminals src dst S).card=0 by omega]
  · exact (Nat.pow_le_pow_left cells _).trans (Nat.pow_le_pow_right (by omega) cells)
