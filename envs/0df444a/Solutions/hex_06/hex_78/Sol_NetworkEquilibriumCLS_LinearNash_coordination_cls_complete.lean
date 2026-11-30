-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.coordination_cls_complete
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:43:57.074445+00:00
-- url     : https://prove2.me/submissions/ec8df34f-669e-4244-8bc6-afc1b63e09bf
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ec.hex_76.Thm_NetworkEquilibriumCLS_LinearNash_quadratic_cls_background
import Theorems.hex_10.hex_f9.Thm_NetworkEquilibriumCLS_LinearNash_coordination_to_quadratic
import Theorems.hex_af.hex_cd.Thm_NetworkEquilibriumCLS_LinearNash_coordination_checkable
import Theorems.hex_02.hex_aa.Thm_UnaryQuadraticKKT_Hardness_quadratic_kkt_cls_hard
import Theorems.hex_a2.hex_b4.Thm_NetworkEquilibriumCLS_LinearNash_quadratic_to_bilinear
import Theorems.hex_a3.hex_6b.Thm_NetworkEquilibriumCLS_LinearNash_bilinear_coordination_reduces
import Theorems.hex_62.hex_d4.Thm_NetworkEquilibriumCLS_LinearNash_clsHard_trans
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Theorems.hex_cf.hex_ae.Thm_CookPvsNP_polyTimeComputable_pairSnd

open NetworkEquilibriumCLS.LinearNash

namespace NetworkEquilibriumCLS.LinearNash.CCAux

theorem arith (a c k0 : ℕ) (ha : 1 ≤ a) :
    (a ^ c + c + 1) ^ k0 + k0 ≤ a ^ (c * k0 + (c + 2) ^ k0 + k0) + (c * k0 + (c + 2) ^ k0 + k0) := by
  have h1 : a ^ c + c + 1 ≤ (c + 2) * a ^ c := by
    have : 1 ≤ a ^ c := Nat.one_le_pow _ _ ha
    nlinarith
  have h2 : (a ^ c + c + 1) ^ k0 ≤ (c + 2) ^ k0 * a ^ (c * k0) := by
    calc (a ^ c + c + 1) ^ k0 ≤ ((c + 2) * a ^ c) ^ k0 := Nat.pow_le_pow_left h1 _
      _ = (c + 2) ^ k0 * a ^ (c * k0) := by rw [mul_pow, ← pow_mul]
  rcases Nat.eq_or_lt_of_le ha with h | h
  · subst h; simp only [one_pow, mul_one] at h2 ⊢; omega
  · have h3 : (c + 2) ^ k0 ≤ a ^ ((c + 2) ^ k0) :=
      le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left h _)
    have h4 : (c + 2) ^ k0 * a ^ (c * k0) ≤ a ^ (c * k0 + (c + 2) ^ k0 + k0) := by
      calc (c + 2) ^ k0 * a ^ (c * k0) ≤ a ^ ((c + 2) ^ k0) * a ^ (c * k0) :=
            Nat.mul_le_mul_right _ h3
        _ = a ^ (c * k0 + (c + 2) ^ k0) := by rw [← pow_add]; ring_nf
        _ ≤ a ^ (c * k0 + (c + 2) ^ k0 + k0) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

end NetworkEquilibriumCLS.LinearNash.CCAux

open NetworkEquilibriumCLS.LinearNash.CCAux in
theorem solution : ∃ k : ℕ, CLSComplete (bounded coordinationSearch k) := by
  obtain ⟨k0, hQ, -⟩ := quadratic_cls_background
  obtain ⟨f, hf, ⟨c, hlen⟩, hfx⟩ := coordination_to_quadratic
  obtain ⟨snd, hsnd, hsndspec⟩ := CookPvsNP.polyTimeComputable_pairSnd Bool Bool
  have hbound : ∀ x t : List Bool, t.length ≤ ((f x).length + 1) ^ k0 + k0 →
      t.length ≤ (x.length + 1) ^ (c * k0 + (c + 2) ^ k0 + k0) + (c * k0 + (c + 2) ^ k0 + k0) := by
    intro x t ht
    have h1 : ((f x).length + 1) ^ k0 ≤ ((x.length + 1) ^ c + c + 1) ^ k0 :=
      Nat.pow_le_pow_left (by have := hlen x; omega) _
    have := arith (x.length + 1) c k0 (by omega)
    omega
  generalize hK : c * k0 + (c + 2) ^ k0 + k0 = K at hbound
  have hred : SearchReduces (bounded coordinationSearch K) (bounded quadraticSearch k0) := by
    refine ⟨f, snd, hf, hsnd, fun x hx => ⟨(hfx x hx).1, fun t ht => ?_⟩⟩
    rw [hsndspec]
    exact ⟨(hfx x hx).2 t ht.1, hbound x t ht.2⟩
  have hhard : CLSHard coordinationSearch :=
    clsHard_trans (clsHard_trans UnaryQuadraticKKT.Hardness.quadratic_kkt_cls_hard
      quadratic_to_bilinear) bilinear_coordination_reduces
  refine ⟨K, ⟨⟨?_, ⟨K, fun x y _ hy => hy.2⟩, coordination_checkable K⟩,
    ConstrSOSP.searchReduces_trans _ _ _ hred hQ.2⟩, ?_⟩
  · intro x hx
    obtain ⟨t, ht⟩ := hQ.1.1 (f x) (hfx x hx).1
    exact ⟨t, (hfx x hx).2 t ht.1, hbound x t ht.2⟩
  · intro R hR
    obtain ⟨g1, g2, hg1, hg2, hg⟩ := hhard R hR
    exact ⟨g1, g2, hg1, hg2, fun s hs => ⟨(hg s hs).1, fun t ht => (hg s hs).2 t ht.1⟩⟩
