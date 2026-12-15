-- Prove2me | Definitions.hex_ae.hex_95.Def_RNotes_P2M_PartI_theorem_7_2_1_const
-- name    : RNotes_P2M_PartI_theorem_7_2_1_const
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:06:30.202782+00:00
-- url     : https://prove2.me/theorems/ae95cb55-99a6-53f4-a4f4-e1a94c3aca90
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_7_2_1_const
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_7_2_1_const` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_7_2_1_const of the rnote repository at 4d5ddaa8.

import Mathlib
import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_83.hex_35.Def_RamanujanLostNotebook_PartI_ch07_ch07OddG
import Definitions.hex_8d.hex_29.Def_RamanujanLostNotebook_PartI_ch07_ch07Product
import Definitions.hex_cc.hex_1f.Def_RNotes_P2M_PartI_theorem_7_2_1_lambert
import Definitions.hex_93.hex_52.Def_RNotes_P2M_PartI_theorem_7_2_1_aux

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Constant term of the normalized logarithm, general `k` (L19–L22)

Helper file (no Prove2Me node header).
-/

noncomputable section
open Filter Asymptotics
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
namespace Ch721Const

open Ch721Kernel Ch721Lambert Ch721Exp

variable {k : ℕ} {χ : ℕ → ℝ}

/-- The finite-prefix limit (L20). -/
def ch07PrefixLim (k : ℕ) (χ : ℕ → ℝ) (M : ℕ) : ℝ :=
  -∑ j ∈ Finset.range M, ∑ r ∈ Finset.Icc 1 (k - 1),
    χ r * Real.log ((r : ℝ) + (k : ℝ) * (j : ℝ))

/-- The constant term of the normalized logarithm (L22). -/
def ch07B (k : ℕ) (χ : ℕ → ℝ) (M : ℕ) : ℝ :=
  ch07Moment k χ 1 / (k : ℝ) * Real.log (M : ℝ) + ch07PrefixLim k χ M -
    ∑ r ∈ Finset.Icc 1 (k - 1), χ r * Real.log (Real.Gamma ((r : ℝ) / (k : ℝ)))

/-- L19: the shifted Lambert tail is within `C_K x/(1-w)` of the geometric
part, where `C_K` bounds `|K'|` on `[0,∞)`. -/
lemma ch07_tail_lipschitz [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (x : ℝ) (hx : 0 < x) (M : ℕ) (hM : 0 < M) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ t : ℝ, 0 ≤ t → ‖iteratedDeriv 1 (ch07Kernel k χ) t‖ ≤ C * Real.exp (-t)) :
    |∑' m : ℕ, (Real.exp (-((k : ℝ) * x)) ^ M) ^ (m + 1) *
        ch07Kernel k χ (((m : ℝ) + 1) * x) / ((m : ℝ) + 1)
      - ch07Kernel k χ 0 * (-Real.log (1 - Real.exp (-((k : ℝ) * x)) ^ M))|
      ≤ C * x / (1 - Real.exp (-((k : ℝ) * x)) ^ M) := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hq0 : 0 < Real.exp (-((k : ℝ) * x)) := Real.exp_pos _
  have hq1 : Real.exp (-((k : ℝ) * x)) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos hkR hx]
  set w : ℝ := Real.exp (-((k : ℝ) * x)) ^ M with hwdef
  have hw0 : 0 < w := by rw [hwdef]; exact pow_pos hq0 M
  have hw1 : w < 1 := by rw [hwdef]; exact pow_lt_one₀ hq0.le hq1 (by omega : M ≠ 0)
  have hden : 0 < 1 - w := by linarith
  have hwabs : ‖w‖ = w := Real.norm_of_nonneg hw0.le
  have hwabs_lt_one : ‖w‖ < 1 := by rw [hwabs]; exact hw1
  -- Mean-value bound: `|K t - K 0| ≤ C t` on `[0, ∞)`.
  have hlip : ∀ t : ℝ, 0 ≤ t → |ch07Kernel k χ t - ch07Kernel k χ 0| ≤ C * t := by
    intro t ht
    have hb : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivWithinAt (ch07Kernel k χ) (iteratedDeriv 1 (ch07Kernel k χ) s)
          (Set.Icc (0 : ℝ) t) s := by
      intro s _
      exact (ch07Kernel_hasDerivAt (χ := χ) k hk1 s).hasDerivWithinAt
    have hbound : ∀ s ∈ Set.Ico (0 : ℝ) t,
        ‖iteratedDeriv 1 (ch07Kernel k χ) s‖ ≤ C := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      calc
        ‖iteratedDeriv 1 (ch07Kernel k χ) s‖ ≤ C * Real.exp (-s) := hC s hs0
        _ ≤ C * 1 := by
          apply mul_le_mul_of_nonneg_left _ hC0
          rw [Real.exp_le_one_iff]
          linarith
        _ = C := by ring
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := ch07Kernel k χ) (f' := fun s : ℝ => iteratedDeriv 1 (ch07Kernel k χ) s)
      (a := 0) (b := t) (C := C) hb hbound t ⟨ht, le_rfl⟩
    rw [Real.norm_eq_abs, sub_zero] at hseg
    exact hseg
  have hker (m : ℕ) :
      |ch07Kernel k χ (((m : ℝ) + 1) * x) - ch07Kernel k χ 0| ≤ C * x * ((m : ℝ) + 1) := by
    have h := hlip (((m : ℝ) + 1) * x) (mul_nonneg (by positivity) hx.le)
    convert h using 1
    ring
  let f : ℕ → ℝ := fun m => w ^ (m + 1) * ch07Kernel k χ (((m : ℝ) + 1) * x) / ((m : ℝ) + 1)
  let g : ℕ → ℝ := fun m =>
    w ^ (m + 1) * (ch07Kernel k χ (((m : ℝ) + 1) * x) - ch07Kernel k χ 0) / ((m : ℝ) + 1)
  let c : ℕ → ℝ := fun m => ch07Kernel k χ 0 * (w ^ (m + 1) / ((m : ℝ) + 1))
  have hlog : HasSum (fun m : ℕ => w ^ (m + 1) / ((m : ℝ) + 1)) (-Real.log (1 - w)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hw0])
  have hc : Summable c := hlog.summable.mul_left (ch07Kernel k χ 0)
  have hg' : Summable (fun m : ℕ => C * x * ‖w‖ ^ (m + 1)) := by
    have hgeo : Summable (fun m : ℕ => ‖w‖ ^ (m + 1)) := by
      have h0 : Summable (fun m : ℕ => ‖w‖ * ‖w‖ ^ m) :=
        Summable.mul_left ‖w‖ (summable_geometric_of_lt_one (norm_nonneg w) hwabs_lt_one)
      exact h0.congr (fun m => by rw [pow_succ]; ring)
    exact Summable.mul_left (C * x) hgeo
  have hbound_g (m : ℕ) : ‖g m‖ ≤ C * x * ‖w‖ ^ (m + 1) := by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hwpow : 0 < w ^ (m + 1) := pow_pos hw0 _
    change ‖w ^ (m + 1) * (ch07Kernel k χ (((m : ℝ) + 1) * x) - ch07Kernel k χ 0) /
      ((m : ℝ) + 1)‖ ≤ C * x * ‖w‖ ^ (m + 1)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hwpow, abs_of_pos hm]
    calc
      w ^ (m + 1) * |ch07Kernel k χ (((m : ℝ) + 1) * x) - ch07Kernel k χ 0| /
          ((m : ℝ) + 1)
          ≤ w ^ (m + 1) * (C * x * ((m : ℝ) + 1)) / ((m : ℝ) + 1) := by
            apply div_le_div_of_nonneg_right _ hm.le
            exact mul_le_mul_of_nonneg_left (hker m) hwpow.le
      _ = C * x * ‖w‖ ^ (m + 1) := by
        rw [hwabs]
        field_simp [hm.ne']
  have hg : Summable g := Summable.of_norm_bounded hg' hbound_g
  have hc_eq : (∑' m : ℕ, c m) = ch07Kernel k χ 0 * (-Real.log (1 - w)) := by
    change (∑' m : ℕ, ch07Kernel k χ 0 * (w ^ (m + 1) / ((m : ℝ) + 1))) = _
    rw [hlog.summable.tsum_mul_left, hlog.tsum_eq]
  have hsum_fg : (∑' m : ℕ, f m) = (∑' m : ℕ, c m) + ∑' m : ℕ, g m := by
    rw [← Summable.tsum_add hc hg]
    apply tsum_congr
    intro m
    change w ^ (m + 1) * ch07Kernel k χ (((m : ℝ) + 1) * x) / ((m : ℝ) + 1) =
      ch07Kernel k χ 0 * (w ^ (m + 1) / ((m : ℝ) + 1)) +
        w ^ (m + 1) * (ch07Kernel k χ (((m : ℝ) + 1) * x) - ch07Kernel k χ 0) /
          ((m : ℝ) + 1)
    ring
  have hsplit : (∑' m : ℕ,
        w ^ (m + 1) * ch07Kernel k χ (((m : ℝ) + 1) * x) / ((m : ℝ) + 1))
      - ch07Kernel k χ 0 * (-Real.log (1 - w)) = ∑' m : ℕ, g m := by
    rw [hsum_fg, hc_eq]
    ring
  have hnorm : |∑' m : ℕ, g m| ≤ ∑' m : ℕ, C * x * ‖w‖ ^ (m + 1) := by
    calc
      |∑' m : ℕ, g m| = ‖∑' m : ℕ, g m‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖g m‖ := norm_tsum_le_tsum_norm hg.norm
      _ ≤ ∑' m : ℕ, C * x * ‖w‖ ^ (m + 1) := hg.norm.tsum_le_tsum hbound_g hg'
  have htsum_geometric : (∑' m : ℕ, C * x * ‖w‖ ^ (m + 1)) = C * x * (w / (1 - w)) := by
    rw [tsum_mul_left]
    have hgeo : (∑' m : ℕ, ‖w‖ ^ (m + 1)) = ‖w‖ * (1 - ‖w‖)⁻¹ := by
      rw [show (fun m : ℕ => ‖w‖ ^ (m + 1)) = (fun m : ℕ => ‖w‖ * ‖w‖ ^ m) by
        funext m; rw [pow_succ]; ring]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hwabs_lt_one]
    rw [hgeo, hwabs]
    field_simp [hden.ne']
  calc
    |∑' m : ℕ, w ^ (m + 1) * ch07Kernel k χ (((m : ℝ) + 1) * x) / ((m : ℝ) + 1)
      - ch07Kernel k χ 0 * (-Real.log (1 - w))|
        = |∑' m : ℕ, g m| := by rw [hsplit]
    _ ≤ ∑' m : ℕ, C * x * ‖w‖ ^ (m + 1) := hnorm
    _ = C * x * (w / (1 - w)) := htsum_geometric
    _ ≤ C * x / (1 - w) := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hden.le
      nlinarith [mul_nonneg (mul_nonneg hC0 hx.le) hw0.le, hw1]

/-- The gap ratio `(1 - exp(-c x))/x` tends to `c`. -/
lemma ch07_gap_limit (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => (1 - Real.exp (-c * x)) / x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  have hlin : HasDerivAt (fun x : ℝ => -c * x) (-c) 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (-c) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-c * (0 : ℝ))).comp 0 hlin
  have hgap : HasDerivAt (fun x : ℝ => 1 - Real.exp (-c * x)) c 0 := by
    simpa using hexp.const_sub (1 : ℝ)
  simpa only [zero_add, mul_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using hgap.tendsto_slope_zero_right

/-- `log x - log (1 - exp(-c x))` tends to `-log c`. -/
lemma ch07_log_gap (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.log x - Real.log (1 - Real.exp (-c * x)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.log c)) := by
  have hC := (Real.continuousAt_log hc.ne').tendsto.comp (ch07_gap_limit c hc)
  apply (hC.neg).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have hg : 1 - Real.exp (-c * x) ≠ 0 := by
    have hpos : 0 < 1 - Real.exp (-c * x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hx'))
    exact hpos.ne'
  change -(Real.log ((1 - Real.exp (-c * x)) / x)) =
    Real.log x - Real.log (1 - Real.exp (-c * x))
  rw [Real.log_div hg hx'.ne']
  ring

/-- L20: the finite prefix tends to `ch07PrefixLim`. -/
lemma ch07_prefix_limit [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) (M : ℕ) :
    Tendsto (fun x : ℝ => ch07Prefix k χ x M)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ch07PrefixLim k χ M)) := by
  have hpoint : ∀ᶠ x in nhdsWithin 0 (Set.Ioi 0),
      ch07Prefix k χ x M =
        ∑ j ∈ Finset.range M, ∑ r ∈ Finset.Icc 1 (k - 1),
          χ r * (Real.log x - Real.log (1 - Real.exp (-((r : ℝ) + (k : ℝ) * (j : ℝ)) * x))) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have step1 : (∑ r ∈ Finset.Icc 1 (k - 1), χ r *
          ∑ j ∈ Finset.range M, (-Real.log (1 - Real.exp (-((r : ℝ) + (k : ℝ) * (j : ℝ)) * x))))
        = ∑ r ∈ Finset.Icc 1 (k - 1), ∑ j ∈ Finset.range M,
          (χ r * (-Real.log (1 - Real.exp (-((r : ℝ) + (k : ℝ) * (j : ℝ)) * x)))) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mul_sum]
    unfold ch07Prefix
    rw [step1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show (∑ r ∈ Finset.Icc 1 (k - 1),
          χ r * (Real.log x - Real.log (1 - Real.exp (-((r : ℝ) + (k : ℝ) * (j : ℝ)) * x))))
        = ∑ r ∈ Finset.Icc 1 (k - 1),
          (χ r * Real.log x - χ r * Real.log (1 - Real.exp (-((r : ℝ) + (k : ℝ) * (j : ℝ)) * x))) by
      apply Finset.sum_congr rfl
      intro r hr
      ring]
    rw [Finset.sum_sub_distrib]
    have hzero : (∑ r ∈ Finset.Icc 1 (k - 1), χ r * Real.log x) = 0 := by
      rw [← Finset.sum_mul, chi_sum_zero hk hprim, zero_mul]
    rw [hzero, zero_sub]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  have hlim : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range M, ∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * (Real.log x - Real.log (1 - Real.exp (-((r : ℝ) + (k : ℝ) * (j : ℝ)) * x))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ j ∈ Finset.range M, ∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * (-Real.log ((r : ℝ) + (k : ℝ) * (j : ℝ))))) := by
    apply tendsto_finsetSum
    intro j hj
    apply tendsto_finsetSum
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hc : 0 < (r : ℝ) + (k : ℝ) * (j : ℝ) := by
      have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hr1)
      positivity
    exact (ch07_log_gap _ hc).const_mul (χ r)
  rw [show ch07PrefixLim k χ M = ∑ j ∈ Finset.range M, ∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * (-Real.log ((r : ℝ) + (k : ℝ) * (j : ℝ))) by
    unfold ch07PrefixLim
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    ring]
  exact hlim.congr' (Filter.EventuallyEq.symm hpoint)

/-- `log (r/k + m) = log (r + k m) - log k`. -/
lemma ch07_log_shift (r m : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) :
    Real.log ((r : ℝ) / (k : ℝ) + (m : ℝ)) =
      Real.log ((r : ℝ) + (k : ℝ) * (m : ℝ)) - Real.log (k : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hr)
  have hrkm : 0 < (r : ℝ) + (k : ℝ) * (m : ℝ) := by positivity
  rw [show (r : ℝ) / (k : ℝ) + (m : ℝ) = ((r : ℝ) + (k : ℝ) * (m : ℝ)) / (k : ℝ) by
    field_simp [hkR.ne']]
  rw [Real.log_div hrkm.ne' hkR.ne']

/-- L21: the prefix limit equals the Gamma-sequence sum minus `(M₁/k) log M`. -/
lemma ch07_prefixLim_gamma [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) (M : ℕ) :
    ch07PrefixLim k χ (M + 1) =
      (∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * Real.BohrMollerup.logGammaSeq ((r : ℝ) / (k : ℝ)) M)
        - ch07Moment k χ 1 / (k : ℝ) * Real.log (M : ℝ) := by
  have hL : ch07PrefixLim k χ (M + 1) =
      -∑ r ∈ Finset.Icc 1 (k - 1), χ r *
        ∑ m ∈ Finset.range (M + 1), Real.log ((r : ℝ) + (k : ℝ) * (m : ℝ)) := by
    unfold ch07PrefixLim
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mul_sum]
  rw [hL]
  have h1 : (∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * Real.BohrMollerup.logGammaSeq ((r : ℝ) / (k : ℝ)) M)
      = ∑ r ∈ Finset.Icc 1 (k - 1),
          (χ r * (((r : ℝ) / (k : ℝ)) * Real.log (M : ℝ)) +
            χ r * Real.log (M.factorial : ℝ) -
            χ r * (∑ m ∈ Finset.range (M + 1), Real.log ((r : ℝ) / (k : ℝ) + (m : ℝ)))) := by
    apply Finset.sum_congr rfl
    intro r hr
    simp only [Real.BohrMollerup.logGammaSeq]
    ring
  have hA : (∑ r ∈ Finset.Icc 1 (k - 1), χ r * (((r : ℝ) / (k : ℝ)) * Real.log (M : ℝ)))
      = ch07Moment k χ 1 / (k : ℝ) * Real.log (M : ℝ) := by
    rw [show (∑ r ∈ Finset.Icc 1 (k - 1), χ r * (((r : ℝ) / (k : ℝ)) * Real.log (M : ℝ)))
        = ∑ r ∈ Finset.Icc 1 (k - 1), (χ r * (r : ℝ) ^ 1) / (k : ℝ) * Real.log (M : ℝ) by
      apply Finset.sum_congr rfl
      intro r hr
      ring]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    unfold ch07Moment
    ring
  have hB : (∑ r ∈ Finset.Icc 1 (k - 1), χ r * Real.log (M.factorial : ℝ)) = 0 := by
    rw [← Finset.sum_mul, chi_sum_zero hk hprim, zero_mul]
  have hC : (∑ r ∈ Finset.Icc 1 (k - 1), χ r *
        (∑ m ∈ Finset.range (M + 1), Real.log ((r : ℝ) / (k : ℝ) + (m : ℝ))))
      = ∑ r ∈ Finset.Icc 1 (k - 1), χ r *
          (∑ m ∈ Finset.range (M + 1), Real.log ((r : ℝ) + (k : ℝ) * (m : ℝ))) := by
    have hstep : ∀ r ∈ Finset.Icc 1 (k - 1),
        χ r * (∑ m ∈ Finset.range (M + 1), Real.log ((r : ℝ) / (k : ℝ) + (m : ℝ)))
          = χ r * (∑ m ∈ Finset.range (M + 1), Real.log ((r : ℝ) + (k : ℝ) * (m : ℝ)))
            - χ r * ((M + 1 : ℕ) * Real.log (k : ℝ)) := by
      intro r hr
      have hlog : (∑ m ∈ Finset.range (M + 1), Real.log ((r : ℝ) / (k : ℝ) + (m : ℝ)))
          = ∑ m ∈ Finset.range (M + 1),
              (Real.log ((r : ℝ) + (k : ℝ) * (m : ℝ)) - Real.log (k : ℝ)) := by
        apply Finset.sum_congr rfl
        intro m hm
        exact ch07_log_shift r m hk (Finset.mem_Icc.mp hr).1
      rw [hlog, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
      push_cast
      ring
    rw [Finset.sum_congr rfl hstep]
    rw [Finset.sum_sub_distrib]
    have hz : (∑ r ∈ Finset.Icc 1 (k - 1), χ r * ((M + 1 : ℕ) * Real.log (k : ℝ))) = 0 := by
      rw [← Finset.sum_mul, chi_sum_zero hk hprim, zero_mul]
    rw [hz, sub_zero]
  exact (calc
    (∑ r ∈ Finset.Icc 1 (k - 1), χ r * Real.BohrMollerup.logGammaSeq ((r : ℝ) / (k : ℝ)) M)
        - ch07Moment k χ 1 / (k : ℝ) * Real.log (M : ℝ)
        = (∑ r ∈ Finset.Icc 1 (k - 1), χ r * (((r : ℝ) / (k : ℝ)) * Real.log (M : ℝ)))
            + (∑ r ∈ Finset.Icc 1 (k - 1), χ r * Real.log (M.factorial : ℝ))
            - (∑ r ∈ Finset.Icc 1 (k - 1), χ r *
                (∑ m ∈ Finset.range (M + 1), Real.log ((r : ℝ) / (k : ℝ) + (m : ℝ))))
            - ch07Moment k χ 1 / (k : ℝ) * Real.log (M : ℝ) := by
          rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = (ch07Moment k χ 1 / (k : ℝ) * Real.log (M : ℝ)) + 0
            - (∑ r ∈ Finset.Icc 1 (k - 1), χ r *
                (∑ m ∈ Finset.range (M + 1), Real.log ((r : ℝ) + (k : ℝ) * (m : ℝ))))
            - ch07Moment k χ 1 / (k : ℝ) * Real.log (M : ℝ) := by rw [hA, hB, hC]
    _ = -∑ r ∈ Finset.Icc 1 (k - 1), χ r *
          (∑ m ∈ Finset.range (M + 1), Real.log ((r : ℝ) + (k : ℝ) * (m : ℝ))) := by ring).symm

/-- Decomposition of `ch07OddG` into prefix, tail and bracket parts. -/
lemma ch07_oddG_decomp [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (x : ℝ) (hx : 0 < x) (M : ℕ) :
    ch07OddG k χ x =
      (ch07Prefix k χ x M - ch07PrefixLim k χ M) +
      ((∑' m : ℕ, (Real.exp (-((k : ℝ) * x)) ^ M) ^ (m + 1) *
          ch07Kernel k χ (((m : ℝ) + 1) * x) / ((m : ℝ) + 1))
        - ch07Kernel k χ 0 * (-Real.log (1 - Real.exp (-((k : ℝ) * x)) ^ M))) +
      ((ch07Moment k χ 1 / (k : ℝ)) *
          (Real.log (1 - Real.exp (-((k : ℝ) * x)) ^ M) -
            Real.log ((k : ℝ) * x))
        + ch07PrefixLim k χ M -
          ∑ r ∈ Finset.Icc 1 (k - 1),
            χ r * Real.log (Real.Gamma ((r : ℝ) / (k : ℝ)))) := by
  unfold ch07OddG
  rw [ch07_log_product_split hk hprim x hx M, ch07Kernel_zero hk hprim]
  ring

/-- `(1 - exp(-k x)^M)/x` tends to `k M`. -/
lemma ch07_tail_ratio_limit (k : ℕ) (M : ℕ) (hk : 3 ≤ k) :
    Tendsto (fun x : ℝ => (1 - (Real.exp (-((k : ℝ) * x))) ^ M) / x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((k : ℝ) * (M : ℝ))) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [pow_zero, sub_self, zero_div, Nat.cast_zero, mul_zero]
    exact tendsto_const_nhds
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  refine (ch07_gap_limit ((k : ℝ) * (M : ℝ)) (mul_pos hkR hMR)).congr ?_
  intro x
  have h : Real.exp (-((k : ℝ) * x)) ^ M = Real.exp (-((k : ℝ) * (M : ℝ)) * x) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h]

/-- The tail majorant `C x/(1-w)` tends to `C/(k M)`. -/
lemma ch07_tail_bound_limit (k : ℕ) (M : ℕ) (hk : 3 ≤ k) (C : ℝ) :
    Tendsto (fun x : ℝ => C * x / (1 - (Real.exp (-((k : ℝ) * x))) ^ M))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (C / ((k : ℝ) * (M : ℝ)))) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [pow_zero, sub_self, div_zero, Nat.cast_zero, mul_zero]
    exact tendsto_const_nhds
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h := (tendsto_const_nhds (x := C)).div (ch07_tail_ratio_limit k M hk) (mul_pos hkR hMR).ne'
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change C / ((1 - (Real.exp (-((k : ℝ) * x))) ^ M) / x) =
    C * x / (1 - (Real.exp (-((k : ℝ) * x))) ^ M)
  rw [div_div_eq_mul_div]

/-- The bracket part tends to its constant term `ch07B`. -/
lemma ch07_bracket_limit [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) (M : ℕ)
    (hM : 0 < M) :
    Tendsto (fun x : ℝ =>
        (ch07Moment k χ 1 / (k : ℝ)) *
          (Real.log (1 - Real.exp (-((k : ℝ) * x)) ^ M) -
            Real.log ((k : ℝ) * x))
        + ch07PrefixLim k χ M -
          ∑ r ∈ Finset.Icc 1 (k - 1),
            χ r * Real.log (Real.Gamma ((r : ℝ) / (k : ℝ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ch07B k χ M)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog : Tendsto (fun x : ℝ =>
      Real.log ((1 - Real.exp (-((k : ℝ) * x)) ^ M) / x) - Real.log (k : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (M : ℝ))) := by
    have h := ((Real.continuousAt_log (mul_pos hkR hMR).ne').tendsto.comp
      (ch07_tail_ratio_limit k M hk)).sub_const (Real.log (k : ℝ))
    rwa [Real.log_mul hkR.ne' hMR.ne', add_sub_cancel_left] at h
  have h2 := ((hlog.const_mul (ch07Moment k χ 1 / (k : ℝ))).add_const
    (ch07PrefixLim k χ M)).sub_const
      (∑ r ∈ Finset.Icc 1 (k - 1), χ r * Real.log (Real.Gamma ((r : ℝ) / (k : ℝ))))
  unfold ch07B
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  have hq0 : 0 < Real.exp (-((k : ℝ) * x)) := Real.exp_pos _
  have hq1 : Real.exp (-((k : ℝ) * x)) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos hkR hx0]
  have hw : 0 < 1 - Real.exp (-((k : ℝ) * x)) ^ M :=
    sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
  rw [Real.log_div hw.ne' hx0.ne', Real.log_mul hkR.ne' hx0.ne']
  ring

/-- The constant term `ch07B M` tends to `0` as `M → ∞`. -/
lemma ch07B_tendsto_zero [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) :
    Tendsto (ch07B k χ) atTop (nhds 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hG : Tendsto (fun M : ℕ => ∑ r ∈ Finset.Icc 1 (k - 1),
      χ r * Real.BohrMollerup.logGammaSeq ((r : ℝ) / (k : ℝ)) M) atTop
      (nhds (∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * Real.log (Real.Gamma ((r : ℝ) / (k : ℝ))))) := by
    apply tendsto_finsetSum
    intro r hr
    have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact (Real.BohrMollerup.tendsto_log_gamma (div_pos hr0 hk0)).const_mul (χ r)
  have h := ((Real.tendsto_log_nat_add_one_sub_log.const_mul
      (ch07Moment k χ 1 / (k : ℝ))).add hG).sub_const
      (∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * Real.log (Real.Gamma ((r : ℝ) / (k : ℝ))))
  rw [mul_zero, zero_add, sub_self] at h
  refine h.congr (fun M => ?_)
  unfold ch07B
  rw [ch07_prefixLim_gamma hk hprim M]
  push_cast
  ring

/-- L22: the normalized logarithm tends to `0` at `0+`. -/
lemma ch07_oddG_tendsto_zero [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) :
    Tendsto (ch07OddG k χ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨C, hC0, hC⟩ := ch07Kernel_jet_bound (χ := χ) k (by omega : 1 ≤ k) 1
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hB := Metric.tendsto_nhds.mp (ch07B_tendsto_zero hk hprim) (ε / 8) (by positivity)
  have hCM : Tendsto (fun M : ℕ => C / ((k : ℝ) * (M : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hkR)
  have hCM' := Metric.tendsto_nhds.mp hCM (ε / 8) (by positivity)
  obtain ⟨M, ⟨hBM, hCMM⟩, hM1⟩ := ((hB.and hCM').and (eventually_ge_atTop 1)).exists
  have hM : 0 < M := by omega
  have e1 := Metric.tendsto_nhds.mp (ch07_prefix_limit hk hprim M) (ε / 8) (by positivity)
  have e2 := Metric.tendsto_nhds.mp (ch07_tail_bound_limit k M hk C) (ε / 8) (by positivity)
  have e3 := Metric.tendsto_nhds.mp (ch07_bracket_limit hk hprim M hM) (ε / 8) (by positivity)
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with x h1 h2 h3 hx
  have hx0 : 0 < x := hx
  have hT := ch07_tail_lipschitz hk hprim x hx0 M hM C hC0 hC
  rw [Real.dist_eq] at h1 h2 h3 hBM hCMM ⊢
  rw [sub_zero] at hBM hCMM ⊢
  rw [ch07_oddG_decomp hk hprim x hx0 M]
  have a1 := abs_lt.mp h1
  have a2 := abs_lt.mp h2
  have a3 := abs_lt.mp h3
  have a4 := abs_lt.mp hBM
  have a5 := abs_lt.mp hCMM
  have a6 := abs_le.mp hT
  rw [abs_lt]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2,
    a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]

end Ch721Const
end RamanujanLostNotebook.PartI
end


