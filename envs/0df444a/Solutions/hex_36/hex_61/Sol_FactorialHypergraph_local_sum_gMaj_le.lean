-- Prove2me | solution 1 for FactorialHypergraph.local_sum_gMaj_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:16:24.268128+00:00
-- url     : https://prove2.me/submissions/7b9e24a1-c55a-47cf-86a8-6e24bddd541e

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Theorems.hex_3f.hex_72.Thm_FactorialHypergraph_gLoc_nonneg
import Theorems.hex_89.hex_dc.Thm_FactorialHypergraph_gMaj_one
import Theorems.hex_c0.hex_f2.Thm_FactorialHypergraph_gMaj_prime_pow


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), gMaj (p ^ e) / (p ^ e : ℝ) ≤ 1 + gLoc p / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  rw [Finset.sum_range_succ']
  have h0 : gMaj (p ^ 0) / ((p : ℝ) ^ 0) = 1 := by simp [gMaj_one]
  rw [h0]
  set x : ℝ := 1 / (p : ℝ) with hxdef
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [hxdef, div_lt_one hppos]; linarith
  have hterm : ∀ i ∈ Finset.range E,
      gMaj (p ^ (i + 1)) / ((p : ℝ) ^ (i + 1)) = gLoc p * x ^ (i + 1) := by
    intro i _
    rw [gMaj_prime_pow hp (by omega), hxdef, div_pow, one_pow, mul_one_div]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hgeo : ∑ i ∈ Finset.range E, x ^ (i + 1) ≤ 1 / ((p : ℝ) - 1) := by
    have hsum : ∑ i ∈ Finset.range E, x ^ (i + 1) = x * ∑ i ∈ Finset.range E, x ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    have hg : ∑ i ∈ Finset.range E, x ^ i ≤ (1 - x)⁻¹ := by
      rw [geom_sum_eq (by linarith) E]
      have hrw : (x ^ E - 1) / (x - 1) = (1 - x ^ E) / (1 - x) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      rw [hrw, inv_eq_one_div, div_le_div_iff_of_pos_right (by linarith)]
      nlinarith [pow_nonneg hx0.le E]
    rw [hsum]
    calc x * ∑ i ∈ Finset.range E, x ^ i ≤ x * (1 - x)⁻¹ := by nlinarith
      _ = 1 / ((p : ℝ) - 1) := by rw [hxdef]; field_simp
  have hgl : 0 ≤ gLoc p := gLoc_nonneg hp
  have hfin : gLoc p * ∑ i ∈ Finset.range E, x ^ (i + 1) ≤ gLoc p * (1 / ((p : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hgeo hgl
  rw [mul_one_div] at hfin
  linarith
end FactorialHypergraph
