-- Prove2me | solution 1 for Montgomery.exists_fracDecomp_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:55:45.882596+00:00
-- url     : https://prove2.me/submissions/3327bfc0-cacf-4ddc-a7e8-5d3ef79a2ae8

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Theorems.hex_9f.hex_a6.Thm_Montgomery_dense_zero_of_small
public import Theorems.hex_14.hex_12.Thm_Montgomery_Dense_pos
public import Theorems.hex_90.hex_90.Thm_Montgomery_abs_zPair_sub_le
public import Theorems.hex_4d.hex_61.Thm_Montgomery_k_pos
public import Theorems.hex_b8.hex_ec.Thm_Montgomery_load_const


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hr : 3 ≤ r) {n : ℕ}
    (hD : Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3))) (hsmall : n < 10 ^ 6 * r ^ 3) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by
  have hD0 := dense_zero_of_small hD (by omega) hsmall
  refine ⟨fun _ => (n : ℝ) ^ 2 / k G part univ, fun _ => by positivity, fun p q hpq => ?_⟩
  have hn : 0 < n := hD0.pos p
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hk : (0 : ℝ) < k G part univ := by
    exact_mod_cast k_pos hD0 (by norm_num) hn univ
  have h33 := abs_zPair_sub_le hD0 hr (by simp) hn hpq
  simp only [mul_zero, zero_mul] at h33
  have hz : (zPair r G p q : ℝ) = k G part univ / n ^ 2 := by
    have := abs_nonpos_iff.1 h33
    linarith
  rw [load_const, hz]
  field_simp
end Montgomery
