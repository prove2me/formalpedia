-- Prove2me | Definitions.hex_bc.hex_9b.Def_RNotes_P2M_PartI_entry_6_5_2_aux
-- name    : RNotes_P2M_PartI_entry_6_5_2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:34:05.726485+00:00
-- url     : https://prove2.me/theorems/bc9bf447-6d67-58a6-bfe4-2fcba979875a
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_6_5_2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_6_5_2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 32 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_6_5_2_aux of the rnote repository at d8d674d3.

import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c4.hex_c5.Def_RNotes_P2M_PartI_entry_6_3_1_iv
import Definitions.hex_31.hex_30.Def_RNotes_P2M_PartI_entry_6_3_1_ii
import Definitions.hex_99.hex_ac.Def_RNotes_P2M_PartI_ch6_rr_real_zero
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

namespace RamanujanLostNotebook.PartI
open Filter
open scoped Topology BigOperators
open ComplexConjugate

noncomputable def e652G (q : ℂ) (x : ℂ) : ℂ := ch6G 0 (1/2) x q
noncomputable def e652H (q : ℂ) (m : ℕ) : ℂ := e652G q ((1/4) * q^m)
noncomputable def e652T (q : ℂ) (m : ℕ) : ℂ := (1/2)^m * e652H q m
noncomputable def e652S (q : ℂ) (n : ℕ) : (ℂ × ℂ) × (ℂ × ℂ) :=
  ch6Continuants (fun n => 2 + q^n) (fun _ => 1) n
noncomputable def e652R (q : ℂ) (n : ℕ) : (ℂ × ℂ) × (ℂ × ℂ) :=
  ch6Continuants (fun n => q^n) (fun n => if n = 0 then 2 else 2 + q^n) n
noncomputable def e652R' (q : ℂ) (n : ℕ) : (ℂ × ℂ) × (ℂ × ℂ) :=
  ch6Continuants (fun n => (1/4) * q^n) (fun n => if n = 0 then 1 else 1 + (1/2) * q^n) n

theorem e652_hb (q : ℂ) (hq : ‖q‖ < 1) :
    ∀ k : ℕ, 1 + (1/2 : ℂ) * q ^ (k + 1) ≠ 0 := by
  intro k h
  have hx : (1/2 : ℂ) * q^(k+1) = -1 := by linear_combination h
  have hnorm : ‖(1/2 : ℂ) * q^(k+1)‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hhalf : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
    rw [hhalf]
    have : ‖q‖^(k+1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    nlinarith [norm_nonneg q]
  rw [hx, norm_neg, norm_one] at hnorm
  exact lt_irrefl _ hnorm

-- F3 / N7: functional equation.
theorem e652_F3 (q : ℂ) (hq : ‖q‖ < 1) (x : ℂ) :
    e652G q x = (1/2) * e652G q (x*q) + (1/2 + x*q) * e652G q (x*q^2) := by
  have h := (entry_6_3_1_iv (1/2) x q hq (e652_hb q hq)).2
  rw [show (1 : ℂ) - 1/2 = 1/2 by norm_num] at h
  simpa [e652G] using h

-- F4 / N8: backward recurrence.
theorem e652_F4 (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    e652T q m = e652T q (m+1) + (2 + q^(m+1)) * e652T q (m+2) := by
  have h := e652_F3 q hq ((1/4) * q^m)
  have h1 : ((1/4 : ℂ) * q^m) * q = (1/4) * q^(m+1) := by rw [pow_succ]; ring
  have h2 : ((1/4 : ℂ) * q^m) * q^2 = (1/4) * q^(m+2) := by
    rw [pow_succ, pow_succ]; ring
  rw [h1, h2] at h
  simp only [e652T, e652H] at h ⊢
  rw [h]
  rw [mul_add]
  have hpow1 : (1/2 : ℂ)^(m+1) = (1/2)^m * (1/2) := by rw [pow_succ]
  have hpow2 : (1/2 : ℂ)^(m+2) = (1/2)^m * (1/4) := by rw [pow_succ, pow_succ]; ring
  rw [hpow1, hpow2]
  ring

-- F8: generic contraction lemma.
theorem e652_F8 (ρ c : ℂ) (hρ : ‖ρ‖ < 1) (x : ℕ → ℂ)
    (hx : Tendsto (fun n => x (n+1) + ρ * x n) atTop (𝓝 c)) :
    Tendsto x atTop (𝓝 (c / (1 + ρ))) := by
  have h1ρ : 1 + ρ ≠ 0 := by
    intro h
    have hρeq : ρ = -1 := by linear_combination h
    rw [hρeq, norm_neg, norm_one] at hρ
    exact lt_irrefl _ hρ
  let e : ℕ → ℂ := fun n => x n - c / (1 + ρ)
  let δ : ℕ → ℂ := fun n => x (n+1) + ρ * x n - c
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have := hx.sub (tendsto_const_nhds (x := c))
    simpa [δ] using this
  have he_rec : ∀ n, e (n+1) = -ρ * e n + δ n := by
    intro n
    simp only [e, δ]
    field_simp [h1ρ]
    ring
  have he_tendsto : Tendsto e atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hρ0 : 0 ≤ ‖ρ‖ := norm_nonneg _
    have h1ρ0 : 0 < 1 - ‖ρ‖ := by linarith
    have hδsmall : ∀ᶠ j in atTop, ‖δ j‖ < (1 - ‖ρ‖) * ε / 2 := by
      have h := hδ.norm
      rw [Metric.tendsto_atTop] at h
      have := h ((1 - ‖ρ‖) * ε / 2) (by positivity)
      simpa using this
    obtain ⟨N, hN⟩ := eventually_atTop.1 hδsmall
    have hbound : ∀ d, ‖e (N+d)‖ ≤ ‖ρ‖^d * ‖e N‖ + ε/2 := by
      intro d
      induction d with
      | zero =>
        rw [Nat.add_zero]
        simp only [pow_zero]
        linarith [hε]
      | succ d ih =>
        have hrec := he_rec (N+d)
        have hδN : ‖δ (N+d)‖ < (1 - ‖ρ‖) * ε / 2 := hN (N+d) (by omega)
        have hstep : ‖e (N + (d+1))‖ ≤ ‖ρ‖ * ‖e (N+d)‖ + ‖δ (N+d)‖ := by
          have hEq : e (N + (d+1)) = -ρ * e (N+d) + δ (N+d) := by
            convert hrec using 2
            ring
          rw [hEq]
          calc
            ‖-ρ * e (N+d) + δ (N+d)‖ ≤ ‖-ρ * e (N+d)‖ + ‖δ (N+d)‖ := norm_add_le _ _
            _ = ‖ρ‖ * ‖e (N+d)‖ + ‖δ (N+d)‖ := by rw [norm_mul, norm_neg]
        calc
          ‖e (N + (d+1))‖ ≤ ‖ρ‖ * ‖e (N+d)‖ + ‖δ (N+d)‖ := hstep
          _ ≤ ‖ρ‖ * (‖ρ‖^d * ‖e N‖ + ε/2) + (1 - ‖ρ‖) * ε / 2 := by
                apply add_le_add
                · exact mul_le_mul_of_nonneg_left ih hρ0
                · exact le_of_lt hδN
          _ = ‖ρ‖^(d+1) * ‖e N‖ + ε/2 := by
                rw [pow_succ]
                ring
    have hpow : Tendsto (fun n => ‖ρ‖^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa using hρ)
    have hpow_small : ∀ᶠ n in atTop, ‖ρ‖^n * ‖e N‖ < ε/2 := by
      have h := hpow.mul_const (‖e N‖)
      rw [Metric.tendsto_atTop] at h
      have := h (ε/2) (by positivity)
      simpa using this
    obtain ⟨M, hM⟩ := eventually_atTop.1 hpow_small
    refine ⟨N + M, fun n hn => ?_⟩
    have hNn : N ≤ n := le_trans (Nat.le_add_right N M) hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNn
    have hd : M ≤ d := Nat.add_le_add_iff_left.mp hn
    have h1 := hbound d
    have h2 : ‖ρ‖^d * ‖e N‖ < ε/2 := hM d hd
    rw [dist_eq_norm, sub_zero]
    linarith
  have : Tendsto (fun n => x n) atTop (𝓝 (c / (1 + ρ))) := by
    have := (tendsto_const_nhds (x := c / (1 + ρ))).add he_tendsto
    simpa [e, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  exact this

theorem e652S_step (q : ℂ) (n : ℕ) :
    e652S q (n+1) =
      (((e652S q n).1.2,
        1*(e652S q n).1.2 + (2+q^(n+1))*(e652S q n).1.1),
       ((e652S q n).2.2,
        1*(e652S q n).2.2 + (2+q^(n+1))*(e652S q n).2.1)) := by
  simp only [e652S, ch6Continuants]

-- F5: invariant.
theorem e652_F5 (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ((e652S q n).1.2 * e652T q (n+1) + (2+q^(n+1)) * (e652S q n).1.1 * e652T q (n+2) = e652T q 0) ∧
    ((e652S q n).2.2 * e652T q (n+1) + (2+q^(n+1)) * (e652S q n).2.1 * e652T q (n+2) = e652T q 1) := by
  induction n with
  | zero =>
    constructor
    · simp only [e652S, ch6Continuants]
      simpa using (e652_F4 q hq 0).symm
    · simp [e652S, ch6Continuants]
  | succ n ih =>
    rw [e652S_step]
    simp only [Prod.fst, Prod.snd]
    constructor
    · calc
        _ = (e652S q n).1.2 * e652T q (n+1) + (2+q^(n+1)) * (e652S q n).1.1 * e652T q (n+2) := by
              rw [e652_F4 q hq (n+1)]
              ring
        _ = _ := ih.1
    · calc
        _ = (e652S q n).2.2 * e652T q (n+1) + (2+q^(n+1)) * (e652S q n).2.1 * e652T q (n+2) := by
              rw [e652_F4 q hq (n+1)]
              ring
        _ = _ := ih.2

noncomputable def e652M (q : ℂ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 + ‖q‖^j / 4)

theorem e652M_nonneg (q : ℂ) (n : ℕ) : 0 ≤ e652M q n := by
  unfold e652M
  exact Finset.prod_nonneg fun j _ => by positivity

theorem e652S_bound (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖(e652S q n).1.2‖ ≤ 2^(n+1) * e652M q n ∧
    ‖(e652S q n).1.1‖ ≤ 2^n * e652M q n ∧
    ‖(e652S q n).2.2‖ ≤ 2^(n+1) * e652M q n ∧
    ‖(e652S q n).2.1‖ ≤ 2^n * e652M q n := by
  induction n with
  | zero =>
    simp [e652S, ch6Continuants, e652M]
  | succ n ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    have hMstep : e652M q (n+1) = e652M q n * (1 + ‖q‖^n/4) := by
      simp [e652M, Finset.prod_range_succ]
    have hM0 : 0 ≤ e652M q n := e652M_nonneg q n
    have hMle : e652M q n ≤ e652M q (n+1) := by
      rw [hMstep]
      have hfac : (1:ℝ) ≤ 1 + ‖q‖^n/4 := by
        have := pow_nonneg (norm_nonneg q) n; linarith
      exact le_mul_of_one_le_right hM0 hfac
    have hqle : ‖q‖^(n+1) ≤ ‖q‖^n :=
      pow_le_pow_of_le_one (norm_nonneg q) (le_of_lt hq) (Nat.le_succ n)
    have hstep (x y : ℂ) (hx : ‖x‖ ≤ 2^(n+1) * e652M q n)
        (hy : ‖y‖ ≤ 2^n * e652M q n) :
        ‖x + (2+q^(n+1))*y‖ ≤ 2^(n+2) * e652M q (n+1) := by
      calc
        ‖x + (2+q^(n+1))*y‖ ≤ ‖x‖ + (2+‖q‖^(n+1))*‖y‖ := by
          calc
            ‖x + (2+q^(n+1))*y‖ ≤ ‖x‖ + ‖(2+q^(n+1))*y‖ := norm_add_le _ _
            _ = ‖x‖ + ‖(2+q^(n+1))‖ * ‖y‖ := by rw [norm_mul]
            _ ≤ ‖x‖ + (2+‖q‖^(n+1))*‖y‖ := by
                apply add_le_add_right
                apply mul_le_mul_of_nonneg_right _ (norm_nonneg y)
                calc
                  ‖(2:ℂ) + q^(n+1)‖ ≤ ‖(2:ℂ)‖ + ‖q^(n+1)‖ := norm_add_le _ _
                  _ = 2 + ‖q‖^(n+1) := by rw [norm_pow]; norm_num
        _ ≤ 2^(n+1) * e652M q n + (2+‖q‖^(n+1)) * (2^n * e652M q n) := by
              apply add_le_add
              · exact hx
              · exact mul_le_mul_of_nonneg_left hy
                  (by exact add_nonneg (by norm_num) (pow_nonneg (norm_nonneg q) (n+1)))
        _ ≤ 2^(n+1) * e652M q n + (2+‖q‖^n) * (2^n * e652M q n) := by
              apply add_le_add_right
              exact mul_le_mul_of_nonneg_right
                (by linarith [hqle]) (by positivity : (0:ℝ) ≤ 2^n * e652M q n)
        _ = 2^(n+2) * e652M q (n+1) := by
              rw [hMstep]
              have hp : (2:ℝ)^(n+2) = 4 * 2^n := by rw [pow_add]; ring
              rw [hp]
              ring
    rw [e652S_step]
    simp only [Prod.snd]
    exact ⟨by simpa using hstep _ _ h1 h2,
      h1.trans (mul_le_mul_of_nonneg_left hMle (by positivity)),
      by simpa using hstep _ _ h3 h4,
      h3.trans (mul_le_mul_of_nonneg_left hMle (by positivity))⟩

theorem e652M_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, e652M q n ≤ C := by
  have hs' : Summable (fun n : ℕ => ‖q‖^n / 4) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).div_const 4
  have hs : Summable (fun n : ℕ => ‖(‖q‖^n / 4 : ℝ)‖) := hs'.norm
  have hm : Tendsto (e652M q) atTop (𝓝 (∏' j : ℕ, (1 + ‖q‖^j / 4))) :=
    (multipliable_one_add_of_summable hs).tendsto_prod_tprod_nat
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto (e652M q) hm).exists_norm_le
  have hh (n : ℕ) : e652M q n ≤ C := by
    have h := hC _ ⟨n,rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (e652M_nonneg q n)] at h
    exact h
  exact ⟨C,(e652M_nonneg q 0).trans (hh 0),hh⟩

-- F6: growth bound.
theorem e652_F6 (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖(e652S q n).1.1‖ ≤ C * 2^(n+1) ∧
      ‖(e652S q n).1.2‖ ≤ C * 2^(n+1) ∧
      ‖(e652S q n).2.1‖ ≤ C * 2^(n+1) ∧
      ‖(e652S q n).2.2‖ ≤ C * 2^(n+1) := by
  obtain ⟨C,hC0,hC⟩ := e652M_bound q hq
  refine ⟨C, hC0, fun n => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := e652S_bound q hq n
  have hp1 : (0:ℝ) ≤ 2^n := by positivity
  have hp2 : (0:ℝ) ≤ 2^(n+1) := by positivity
  have hpow : (2:ℝ)^n ≤ 2^(n+1) := by rw [pow_succ]; nlinarith [hp1]
  have h1' : ‖(e652S q n).1.2‖ ≤ C * 2^(n+1) := by
    have := h1.trans (mul_le_mul_of_nonneg_left (hC n) hp2)
    nlinarith [this, hC0]
  have h2' : ‖(e652S q n).1.1‖ ≤ C * 2^(n+1) := by
    have h2a : ‖(e652S q n).1.1‖ ≤ 2^n * C := h2.trans (mul_le_mul_of_nonneg_left (hC n) hp1)
    nlinarith [h2a, hC0, hpow]
  have h3' : ‖(e652S q n).2.2‖ ≤ C * 2^(n+1) := by
    have := h3.trans (mul_le_mul_of_nonneg_left (hC n) hp2)
    nlinarith [this, hC0]
  have h4' : ‖(e652S q n).2.1‖ ≤ C * 2^(n+1) := by
    have h4a : ‖(e652S q n).2.1‖ ≤ 2^n * C := h4.trans (mul_le_mul_of_nonneg_left (hC n) hp1)
    nlinarith [h4a, hC0, hpow]
  exact ⟨h2', h1', h4', h3'⟩

-- N10: backward half-plane lemma.
theorem e652_N10 (k : ℝ) (hk : 1 ≤ k) (u z : ℂ) (hu : ‖u‖ < 1) (hz : 1/2 ≤ z.re) :
    1/2 ≤ (1 + ((k : ℂ) + u) / z).re := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; norm_num at hz
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have hre : -‖z‖ ≤ (u * conj z).re := by
    have h1 : -(‖u * conj z‖) ≤ (u * conj z).re := by
      have h := Complex.abs_re_le_norm (u * conj z)
      linarith [neg_abs_le (u * conj z).re]
    have h2 : ‖u * conj z‖ = ‖u‖ * ‖z‖ := by rw [norm_mul, Complex.norm_conj]
    have h3 : ‖u‖ * ‖z‖ ≤ 1 * ‖z‖ := by
      exact mul_le_mul_of_nonneg_right (le_of_lt hu) (norm_nonneg z)
    linarith
  have hkey : Complex.normSq z * ((1 + ((k:ℂ)+u)/z).re - 1/2) =
      Complex.normSq z / 2 + k * z.re + (u * conj z).re := by
    rw [Complex.add_re, Complex.one_re, Complex.div_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    rw [Complex.normSq_apply]
    field_simp
    simp only [Complex.add_im, Complex.ofReal_im, Complex.add_re, Complex.ofReal_re]
    ring
  have hnonneg : 0 ≤ Complex.normSq z * ((1 + ((k:ℂ)+u)/z).re - 1/2) := by
    rw [hkey]
    have hnsq : Complex.normSq z = ‖z‖^2 := Complex.normSq_eq_norm_sq z
    rw [hnsq]
    nlinarith [sq_nonneg (‖z‖ - 1), hz, hre, norm_nonneg z, hk]
  have h := (mul_nonneg_iff_of_pos_left hns).mp hnonneg
  linarith

noncomputable def e652x (q : ℂ) (n : ℕ) : ℂ := (e652S q n).1.2 / (2:ℂ)^n
noncomputable def e652y (q : ℂ) (n : ℕ) : ℂ := (e652S q n).2.2 / (2:ℂ)^n

-- The invariant in normalized form (F5 with T_m = 2^{-m} H_m, multiplied by 2).
theorem e652x_inv (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    e652x q (n+1) * e652H q (n+2) + (1/2 + (1/4)*q^(n+2)) * e652x q n * e652H q (n+3) =
      2 * e652T q 0 := by
  have h := (e652_F5 q hq (n+1)).1
  have hmain : e652x q (n+1) * e652H q (n+2) + (1/2 + (1/4)*q^(n+2)) * e652x q n * e652H q (n+3)
      = 2 * ((e652S q (n+1)).1.2 * e652T q (n+2) + (2+q^(n+2)) * (e652S q n).1.2 * e652T q (n+3)) := by
    simp only [e652x, e652T, e652H, one_div, inv_pow]
    have h2n : (2:ℂ)^n ≠ 0 := pow_ne_zero n (by norm_num)
    have h2np1 : (2:ℂ)^(n+1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h2n, h2np1]
    ring
  have hstep11 : (e652S q (n+1)).1.1 = (e652S q n).1.2 := by
    rw [e652S_step]
  rw [hstep11] at h
  rw [hmain]
  have h' : (e652S q (n+1)).1.2 * e652T q (n+2) + (2+q^(n+2)) * (e652S q n).1.2 * e652T q (n+3) = e652T q 0 := by
    simpa [show n+1+1 = n+2 by omega, show n+1+2 = n+3 by omega] using h
  rw [h']

theorem e652y_inv (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    e652y q (n+1) * e652H q (n+2) + (1/2 + (1/4)*q^(n+2)) * e652y q n * e652H q (n+3) =
      2 * e652T q 1 := by
  have h := (e652_F5 q hq (n+1)).2
  have hmain : e652y q (n+1) * e652H q (n+2) + (1/2 + (1/4)*q^(n+2)) * e652y q n * e652H q (n+3)
      = 2 * ((e652S q (n+1)).2.2 * e652T q (n+2) + (2+q^(n+2)) * (e652S q n).2.2 * e652T q (n+3)) := by
    simp only [e652y, e652T, e652H, one_div, inv_pow]
    have h2n : (2:ℂ)^n ≠ 0 := pow_ne_zero n (by norm_num)
    have h2np1 : (2:ℂ)^(n+1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h2n, h2np1]
    ring
  have hstep21 : (e652S q (n+1)).2.1 = (e652S q n).2.2 := by
    rw [e652S_step]
  rw [hstep21] at h
  rw [hmain]
  have h' : (e652S q (n+1)).2.2 * e652T q (n+2) + (2+q^(n+2)) * (e652S q n).2.2 * e652T q (n+3) = e652T q 1 := by
    simpa [show n+1+1 = n+2 by omega, show n+1+2 = n+3 by omega] using h
  rw [h']

-- A bounded complex sequence times a sequence tending to zero tends to zero.
theorem e652_tendsto_mul_zero_of_bounded {f g : ℕ → ℂ} (hg : Tendsto g atTop (𝓝 0))
    (B : ℝ) (hf : ∀ n, ‖f n‖ ≤ B) : Tendsto (fun n => f n * g n) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (norm_nonneg (f 0)).trans (hf 0)
  rcases eq_or_lt_of_le hB0 with hB | hB
  · have hfz : ∀ n, f n = 0 := by
      intro n
      have h := hf n
      rw [← hB] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    simpa [hfz] using tendsto_const_nhds (x := (0:ℂ))
  · rw [Metric.tendsto_atTop] at hg ⊢
    intro ε hε
    have hδ : 0 < ε / B := div_pos hε hB
    obtain ⟨N, hN⟩ := hg (ε / B) hδ
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, sub_zero]
    have hgn : ‖g n‖ < ε / B := by simpa [dist_eq_norm] using hN n hn
    calc
      ‖f n * g n‖ = ‖f n‖ * ‖g n‖ := norm_mul _ _
      _ ≤ B * ‖g n‖ := mul_le_mul_of_nonneg_right (hf n) (norm_nonneg _)
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hgn hB
      _ = ε := by field_simp

-- F7: the normalised continuants converge.
theorem e652_F7x (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n => e652x q (n+1) + (1/2) * e652x q n) atTop (𝓝 (2 * e652T q 0)) := by
  obtain ⟨C, hC0, hC⟩ := e652_F6 q hq
  have hx_bound : ∀ n, ‖e652x q n‖ ≤ 2 * C := by
    intro n
    have h := (hC n).2.1
    have h2n : ‖(2:ℂ)^n‖ = (2:ℝ)^n := by rw [norm_pow]; norm_num
    have hpow : (0:ℝ) < (2:ℝ)^n := by positivity
    simp only [e652x]
    rw [norm_div, h2n]
    calc
      ‖(e652S q n).1.2‖ / (2:ℝ)^n ≤ (C * 2^(n+1)) / 2^n :=
        div_le_div_of_nonneg_right h hpow.le
      _ = 2 * C := by
        rw [pow_succ]
        field_simp
  have hH : Tendsto (fun m => e652H q m) atTop (𝓝 1) := by
    simpa [e652H, e652G] using ch6G_tail_tendsto (1/2) (1/4) q hq (e652_hb q hq)
  have hH2 : Tendsto (fun n => e652H q (n+2)) atTop (𝓝 1) :=
    hH.comp (tendsto_add_atTop_nat 2)
  have hH3 : Tendsto (fun n => e652H q (n+3)) atTop (𝓝 1) :=
    hH.comp (tendsto_add_atTop_nat 3)
  have hqpow : Tendsto (fun n => q^(n+2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 2)
  have hmain : Tendsto (fun n => e652x q (n+1) * e652H q (n+2) + (1/2 + (1/4)*q^(n+2)) * e652x q n * e652H q (n+3)) atTop (𝓝 (2 * e652T q 0)) := by
    apply Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards with n
    exact (e652x_inv q hq n).symm
  have h1 : Tendsto (fun n => e652x q (n+1) * (e652H q (n+2) - 1)) atTop (𝓝 0) :=
    e652_tendsto_mul_zero_of_bounded (by simpa using hH2.sub (tendsto_const_nhds (x := (1:ℂ)))) (2*C) (fun n => hx_bound (n+1))
  have h2 : Tendsto (fun n => (1/2) * e652x q n * (e652H q (n+3) - 1)) atTop (𝓝 0) := by
    have h := e652_tendsto_mul_zero_of_bounded (by simpa using hH3.sub (tendsto_const_nhds (x := (1:ℂ)))) (2*C) hx_bound
    convert h.const_mul (1/2) using 1 <;> ring
  have h3 : Tendsto (fun n => (1/4) * q^(n+2) * e652x q n * e652H q (n+3)) atTop (𝓝 0) := by
    have hq' : Tendsto (fun n => (1/4) * q^(n+2)) atTop (𝓝 0) := by
      convert hqpow.const_mul (1/4) using 1 <;> ring
    have hprod : Tendsto (fun n => ((1/4) * q^(n+2)) * e652x q n) atTop (𝓝 0) := by
      simpa [mul_comm] using e652_tendsto_mul_zero_of_bounded hq' (2*C) hx_bound
    have := hprod.mul hH3
    simpa [mul_assoc] using this
  have herr : Tendsto (fun n => e652x q (n+1) * (e652H q (n+2) - 1) + (1/2) * e652x q n * (e652H q (n+3) - 1) + (1/4) * q^(n+2) * e652x q n * e652H q (n+3)) atTop (𝓝 0) := by
    simpa [add_assoc] using h1.add (h2.add h3)
  have hdiff : Tendsto (fun n => (e652x q (n+1) * e652H q (n+2) + (1/2 + (1/4)*q^(n+2)) * e652x q n * e652H q (n+3)) - (e652x q (n+1) + (1/2) * e652x q n)) atTop (𝓝 0) := by
    have heq : (fun n => (e652x q (n+1) * e652H q (n+2) + (1/2 + (1/4)*q^(n+2)) * e652x q n * e652H q (n+3)) - (e652x q (n+1) + (1/2) * e652x q n))
        = (fun n => e652x q (n+1) * (e652H q (n+2) - 1) + (1/2) * e652x q n * (e652H q (n+3) - 1) + (1/4) * q^(n+2) * e652x q n * e652H q (n+3)) := by
      funext n; ring
    rw [heq]
    exact herr
  have := hmain.sub hdiff
  simpa using this

theorem e652_F7y (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n => e652y q (n+1) + (1/2) * e652y q n) atTop (𝓝 (2 * e652T q 1)) := by
  obtain ⟨C, hC0, hC⟩ := e652_F6 q hq
  have hy_bound : ∀ n, ‖e652y q n‖ ≤ 2 * C := by
    intro n
    have h := (hC n).2.2.2
    have h2n : ‖(2:ℂ)^n‖ = (2:ℝ)^n := by rw [norm_pow]; norm_num
    have hpow : (0:ℝ) < (2:ℝ)^n := by positivity
    simp only [e652y]
    rw [norm_div, h2n]
    calc
      ‖(e652S q n).2.2‖ / (2:ℝ)^n ≤ (C * 2^(n+1)) / 2^n :=
        div_le_div_of_nonneg_right h hpow.le
      _ = 2 * C := by
        rw [pow_succ]
        field_simp
  have hH : Tendsto (fun m => e652H q m) atTop (𝓝 1) := by
    simpa [e652H, e652G] using ch6G_tail_tendsto (1/2) (1/4) q hq (e652_hb q hq)
  have hH2 : Tendsto (fun n => e652H q (n+2)) atTop (𝓝 1) :=
    hH.comp (tendsto_add_atTop_nat 2)
  have hH3 : Tendsto (fun n => e652H q (n+3)) atTop (𝓝 1) :=
    hH.comp (tendsto_add_atTop_nat 3)
  have hqpow : Tendsto (fun n => q^(n+2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 2)
  have hmain : Tendsto (fun n => e652y q (n+1) * e652H q (n+2) + (1/2 + (1/4)*q^(n+2)) * e652y q n * e652H q (n+3)) atTop (𝓝 (2 * e652T q 1)) := by
    apply Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards with n
    exact (e652y_inv q hq n).symm
  have h1 : Tendsto (fun n => e652y q (n+1) * (e652H q (n+2) - 1)) atTop (𝓝 0) :=
    e652_tendsto_mul_zero_of_bounded (by simpa using hH2.sub (tendsto_const_nhds (x := (1:ℂ)))) (2*C) (fun n => hy_bound (n+1))
  have h2 : Tendsto (fun n => (1/2) * e652y q n * (e652H q (n+3) - 1)) atTop (𝓝 0) := by
    have h := e652_tendsto_mul_zero_of_bounded (by simpa using hH3.sub (tendsto_const_nhds (x := (1:ℂ)))) (2*C) hy_bound
    convert h.const_mul (1/2) using 1 <;> ring
  have h3 : Tendsto (fun n => (1/4) * q^(n+2) * e652y q n * e652H q (n+3)) atTop (𝓝 0) := by
    have hq' : Tendsto (fun n => (1/4) * q^(n+2)) atTop (𝓝 0) := by
      convert hqpow.const_mul (1/4) using 1 <;> ring
    have hprod : Tendsto (fun n => ((1/4) * q^(n+2)) * e652y q n) atTop (𝓝 0) := by
      simpa [mul_comm] using e652_tendsto_mul_zero_of_bounded hq' (2*C) hy_bound
    have := hprod.mul hH3
    simpa [mul_assoc] using this
  have herr : Tendsto (fun n => e652y q (n+1) * (e652H q (n+2) - 1) + (1/2) * e652y q n * (e652H q (n+3) - 1) + (1/4) * q^(n+2) * e652y q n * e652H q (n+3)) atTop (𝓝 0) := by
    simpa [add_assoc] using h1.add (h2.add h3)
  have hdiff : Tendsto (fun n => (e652y q (n+1) * e652H q (n+2) + (1/2 + (1/4)*q^(n+2)) * e652y q n * e652H q (n+3)) - (e652y q (n+1) + (1/2) * e652y q n)) atTop (𝓝 0) := by
    have heq : (fun n => (e652y q (n+1) * e652H q (n+2) + (1/2 + (1/4)*q^(n+2)) * e652y q n * e652H q (n+3)) - (e652y q (n+1) + (1/2) * e652y q n))
        = (fun n => e652y q (n+1) * (e652H q (n+2) - 1) + (1/2) * e652y q n * (e652H q (n+3) - 1) + (1/4) * q^(n+2) * e652y q n * e652H q (n+3)) := by
      funext n; ring
    rw [heq]
    exact herr
  have := hmain.sub hdiff
  simpa using this

theorem e652R_step (q : ℂ) (n : ℕ) :
    e652R q (n+1) =
      (((e652R q n).1.2,
        (2+q^(n+1))*(e652R q n).1.2 + q^(n+1)*(e652R q n).1.1),
       ((e652R q n).2.2,
        (2+q^(n+1))*(e652R q n).2.2 + q^(n+1)*(e652R q n).2.1)) := by
  simp only [e652R, ch6Continuants, Nat.succ_ne_zero, if_false]

theorem e652R'_step (q : ℂ) (n : ℕ) :
    e652R' q (n+1) =
      (((e652R' q n).1.2,
        (1+(1/2)*q^(n+1))*(e652R' q n).1.2 + (1/4)*q^(n+1)*(e652R' q n).1.1),
       ((e652R' q n).2.2,
        (1+(1/2)*q^(n+1))*(e652R' q n).2.2 + (1/4)*q^(n+1)*(e652R' q n).2.1)) := by
  simp only [e652R', ch6Continuants, Nat.succ_ne_zero, if_false]

-- F1: scaling between the right fraction and its normalized form.
theorem e652_F1 (q : ℂ) (n : ℕ) :
    (e652R q n).1.2 = 2^(n+1) * (e652R' q n).1.2 ∧
    (e652R q n).2.2 = 2^n * (e652R' q n).2.2 := by
  have hmain : ∀ n, (e652R q n).1.1 = 2^n * (e652R' q n).1.1 ∧
      (e652R q n).1.2 = 2^(n+1) * (e652R' q n).1.2 ∧
      (e652R q n).2.1 = 2^n / 2 * (e652R' q n).2.1 ∧
      (e652R q n).2.2 = 2^n * (e652R' q n).2.2 := by
    intro n
    induction n with
    | zero =>
      simp [e652R, e652R', ch6Continuants]
    | succ n ih =>
      obtain ⟨h11, h12, h21, h22⟩ := ih
      rw [e652R_step q n, e652R'_step q n]
      simp only [Prod.fst, Prod.snd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h12]
      · rw [h12, h11]
        have hp1 : (2:ℂ)^(n+1) = 2 * 2^n := by rw [pow_succ]; ring
        have hp2 : (2:ℂ)^(n+1+1) = 4 * 2^n := by rw [pow_succ, pow_succ]; ring
        rw [hp1, hp2]
        ring
      · rw [h22]
        have hp1 : (2:ℂ)^(n+1) = 2 * 2^n := by rw [pow_succ]; ring
        rw [hp1]
        ring
      · rw [h22, h21]
        have hp1 : (2:ℂ)^(n+1) = 2 * 2^n := by rw [pow_succ]; ring
        rw [hp1]
        ring
  exact ⟨(hmain n).2.1, (hmain n).2.2.2⟩

-- NV: G(1/4) ≠ 0.
theorem e652_NV (q : ℂ) (hq : ‖q‖ < 1) : e652G q (1/4) ≠ 0 := by
  have hH : Tendsto (fun m => e652H q m) atTop (𝓝 1) := by
    simpa [e652H, e652G] using ch6G_tail_tendsto (1/2) (1/4) q hq (e652_hb q hq)
  have hHsmall : ∀ᶠ m in atTop, ‖e652H q m - 1‖ < 1/8 := by
    have h := (hH.sub (tendsto_const_nhds (x := (1:ℂ)))).norm
    rw [Metric.tendsto_atTop] at h
    obtain ⟨N, hN⟩ := h (1/8) (by norm_num)
    exact eventually_atTop.2 ⟨N, fun n hn => by simpa using hN n hn⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 hHsmall
  have hbase : 1/2 ≤ (e652T q M / e652T q (M+1)).re ∧ e652T q M ≠ 0 ∧ e652T q (M+1) ≠ 0 := by
    have hHM : ‖e652H q M - 1‖ < 1/8 := hM M le_rfl
    have hHM1 : ‖e652H q (M+1) - 1‖ < 1/8 := hM (M+1) (by omega)
    have hHMne : e652H q M ≠ 0 := by
      intro h; rw [h] at hHM; simp at hHM; linarith
    have hHM1ne : e652H q (M+1) ≠ 0 := by
      intro h; rw [h] at hHM1; simp at hHM1; linarith
    have hTMne : e652T q M ≠ 0 := by
      simp only [e652T]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hHMne
    have hTM1ne : e652T q (M+1) ≠ 0 := by
      simp only [e652T]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hHM1ne
    have hratio : e652T q M / e652T q (M+1) = 2 * (e652H q M / e652H q (M+1)) := by
      simp only [e652T]
      field_simp [hHMne, hHM1ne]
      ring
    have hclose : ‖e652H q M / e652H q (M+1) - 1‖ < 1/2 := by
      have hdiff : e652H q M / e652H q (M+1) - 1 = (e652H q M - e652H q (M+1)) / e652H q (M+1) := by
        field_simp [hHM1ne]
      rw [hdiff, norm_div]
      have hnum : ‖e652H q M - e652H q (M+1)‖ < 1/4 := by
        calc
          ‖e652H q M - e652H q (M+1)‖ = ‖(e652H q M - 1) - (e652H q (M+1) - 1)‖ := by ring_nf
          _ ≤ ‖e652H q M - 1‖ + ‖e652H q (M+1) - 1‖ := norm_sub_le _ _
          _ < 1/4 := by linarith
      have hden : (7/8 : ℝ) < ‖e652H q (M+1)‖ := by
        have h2 : (1:ℝ) - ‖e652H q (M+1)‖ ≤ ‖e652H q (M+1) - 1‖ := by
          have h := abs_norm_sub_norm_le (1 : ℂ) (e652H q (M+1))
          rw [norm_one, norm_sub_rev] at h
          exact (le_abs_self (1 - ‖e652H q (M+1)‖)).trans h
        linarith
      rw [div_lt_iff₀ (lt_trans (by norm_num) hden)]
      nlinarith [hnum, hden]
    have hRe : 1/2 ≤ (e652T q M / e652T q (M+1)).re := by
      rw [hratio]
      have hw : (1/2 : ℝ) < (e652H q M / e652H q (M+1)).re := by
        have h1 := Complex.abs_re_le_norm (e652H q M / e652H q (M+1) - 1)
        have h2 : (e652H q M / e652H q (M+1) - 1).re = (e652H q M / e652H q (M+1)).re - 1 := by simp
        rw [h2] at h1
        linarith [neg_abs_le ((e652H q M / e652H q (M+1)).re - 1), hclose]
      have : (2 * (e652H q M / e652H q (M+1))).re = 2 * (e652H q M / e652H q (M+1)).re := by simp
      rw [this]
      linarith
    exact ⟨hRe, hTMne, hTM1ne⟩
  have hdesc : ∀ m ≤ M, 1/2 ≤ (e652T q m / e652T q (m+1)).re ∧ e652T q m ≠ 0 ∧ e652T q (m+1) ≠ 0 := by
    intro m hm
    refine Nat.decreasingInduction (n := M) (motive := fun m _ => 1/2 ≤ (e652T q m / e652T q (m+1)).re ∧ e652T q m ≠ 0 ∧ e652T q (m+1) ≠ 0) ?_ hbase hm
    intro k hk ih
    obtain ⟨hRe, hT1, hT2⟩ := ih
    have hRe' : 1/2 ≤ (e652T q (k+1) / e652T q (k+2)).re := by
      simpa [show k+1+1 = k+2 by omega] using hRe
    have hT2' : e652T q (k+2) ≠ 0 := by
      simpa [show k+1+1 = k+2 by omega] using hT2
    have hq1 : ‖q^(k+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hratio1 : e652T q k / e652T q (k+1) =
        1 + (2+q^(k+1)) * (e652T q (k+2) / e652T q (k+1)) := by
      have hrec := e652_F4 q hq k
      field_simp [hT1]
      linear_combination hrec
    have hdiv : (2+q^(k+1)) / (e652T q (k+1) / e652T q (k+2)) =
        (2+q^(k+1)) * (e652T q (k+2) / e652T q (k+1)) := by
      field_simp [hT1, hT2']
    have hratio : e652T q k / e652T q (k+1) =
        1 + ((2:ℂ) + q^(k+1)) / (e652T q (k+1) / e652T q (k+2)) := by
      rw [hratio1, hdiv]
    have hN10 := e652_N10 2 (by norm_num) (q^(k+1)) (e652T q (k+1) / e652T q (k+2)) hq1 hRe'
    have hRe'' : 1/2 ≤ (e652T q k / e652T q (k+1)).re := by
      rw [hratio]
      exact hN10
    refine ⟨hRe'', ?_, hT1⟩
    intro hT0
    rw [hT0, zero_div] at hRe''
    norm_num at hRe''
  have h0 := hdesc 0 (Nat.zero_le M)
  intro hG
  have : e652T q 0 = 0 := by
    simp only [e652T, e652H, e652G, pow_zero, one_mul, mul_one]
    exact hG
  exact h0.2.1 this

-- F2: the right fraction converges.
theorem e652_F2 (q : ℂ) (hq : ‖q‖ < 1) (hG : e652G q (1/4) ≠ 0) :
    ch6HasCF true 1 (fun n => q^n) (fun n => if n = 0 then 2 else 2 + q^n)
      (e652G q ((1/4)*q) / (2 * e652G q (1/4))) := by
  obtain ⟨W, hWne, hsum, hA, hB⟩ := ch6_continuants_tendsto (1/2) (1/4) q hq (e652_hb q hq)
  have hA' : Tendsto (fun n => (e652R' q n).1.2) atTop (𝓝 (W * e652G q (1/4))) := by
    simpa [e652R', e652G] using hA
  have hB' : Tendsto (fun n => (e652R' q n).2.2) atTop (𝓝 (W * e652G q ((1/4)*q))) := by
    simpa [e652R', e652G] using hB
  have hlimne : W * e652G q (1/4) ≠ 0 := mul_ne_zero hWne hG
  have hAnz' : ∀ᶠ n in atTop, (e652R' q n).1.2 ≠ 0 := hA'.eventually_ne hlimne
  have hAnz : ∀ᶠ n in atTop, (e652R q n).1.2 ≠ 0 := by
    filter_upwards [hAnz'] with n hn
    rw [(e652_F1 q n).1]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hn
  have hratio : Tendsto (fun n => (e652R q n).2.2 / (e652R q n).1.2) atTop
      (𝓝 (e652G q ((1/4)*q) / (2 * e652G q (1/4)))) := by
    have heq : (fun n => (e652R q n).2.2 / (e652R q n).1.2) =
        (fun n => (e652R' q n).2.2 / (2 * (e652R' q n).1.2)) := by
      funext n
      rw [(e652_F1 q n).1, (e652_F1 q n).2]
      field_simp
      ring
    rw [heq]
    have h2A : Tendsto (fun n => 2 * (e652R' q n).1.2) atTop (𝓝 (2 * (W * e652G q (1/4)))) :=
      hA'.const_mul 2
    have hden : 2 * (W * e652G q (1/4)) ≠ 0 := mul_ne_zero (by norm_num) hlimne
    have hdiv := hB'.div h2A hden
    have hlimval : (W * e652G q ((1/4)*q)) / (2 * (W * e652G q (1/4))) =
        e652G q ((1/4)*q) / (2 * e652G q (1/4)) := by
      field_simp [hWne, hG]
    rw [hlimval] at hdiv
    exact hdiv
  exact ⟨by simpa [e652R] using hAnz, by simpa [e652R] using hratio⟩

-- F9: the left fraction converges.
theorem e652_F9 (q : ℂ) (hq : ‖q‖ < 1) (hG : e652G q (1/4) ≠ 0) :
    ch6HasCF true 1 (fun n => 2+q^n) (fun _ => 1)
      (e652G q ((1/4)*q) / (2 * e652G q (1/4))) := by
  have hxlim : Tendsto (e652x q) atTop (𝓝 (2 * e652T q 0 / (1 + 1/2))) :=
    e652_F8 (1/2) (2 * e652T q 0) (by norm_num) (e652x q) (e652_F7x q hq)
  have hylim : Tendsto (e652y q) atTop (𝓝 (2 * e652T q 1 / (1 + 1/2))) :=
    e652_F8 (1/2) (2 * e652T q 1) (by norm_num) (e652y q) (e652_F7y q hq)
  have hT0ne : e652T q 0 ≠ 0 := by
    simp only [e652T, e652H, e652G, pow_zero, one_mul, mul_one]
    exact hG
  have hxne : 2 * e652T q 0 / (1 + 1/2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hT0ne) (by norm_num)
  have hAnz : ∀ᶠ n in atTop, (e652S q n).1.2 ≠ 0 := by
    have hxne' : ∀ᶠ n in atTop, e652x q n ≠ 0 := hxlim.eventually_ne hxne
    filter_upwards [hxne'] with n hn
    have hx : (e652S q n).1.2 = (2:ℂ)^n * e652x q n := by
      simp only [e652x]
      field_simp
    rw [hx]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hn
  have hratio : Tendsto (fun n => (e652S q n).2.2 / (e652S q n).1.2) atTop
      (𝓝 (e652G q ((1/4)*q) / (2 * e652G q (1/4)))) := by
    have heq : (fun n => (e652S q n).2.2 / (e652S q n).1.2) = (fun n => e652y q n / e652x q n) := by
      funext n
      simp only [e652x, e652y]
      field_simp
    rw [heq]
    have hdiv := hylim.div hxlim hxne
    have hlimval : (2 * e652T q 1 / (1 + 1/2)) / (2 * e652T q 0 / (1 + 1/2)) =
        e652G q ((1/4)*q) / (2 * e652G q (1/4)) := by
      simp only [e652T, e652H, e652G, pow_zero, pow_one, one_mul, mul_one]
      field_simp
    rw [hlimval] at hdiv
    exact hdiv
  exact ⟨by simpa [e652S] using hAnz, by simpa [e652S] using hratio⟩

-- F10: both fractions converge to the same value.
theorem e652_F10 (q : ℂ) (hq : ‖q‖ < 1) (hNV : e652G q (1/4) ≠ 0) :
    ∃ z, ch6HasCF true 1 (fun n => 2+q^n) (fun _ => 1) z ∧
      ch6HasCF true 1 (fun n => q^n) (fun n => if n = 0 then 2 else 2 + q^n) z :=
  ⟨e652G q ((1/4)*q) / (2 * e652G q (1/4)), e652_F9 q hq hNV, e652_F2 q hq hNV⟩

end RamanujanLostNotebook.PartI


