-- Prove2me | Definitions.hex_ec.hex_37.Def_RNotes_P2M_PartI_theorem_7_2_1_least_aux
-- name    : RNotes_P2M_PartI_theorem_7_2_1_least_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:17:40.099749+00:00
-- url     : https://prove2.me/theorems/ec374893-ac33-52ba-9ef9-e72ab77941cb
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_7_2_1_least_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_7_2_1_least_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 48 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_7_2_1_least_aux of the rnote repository at 2f29395f.

import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_b9.hex_28.Def_RamanujanLostNotebook_PartI_ch07_ch07LeastTerm
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
import Definitions.hex_b3.hex_24.Def_RNotes_P2M_PartI_lemma_7_3_1_aux
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Stirling

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary machinery for `theorem_7_2_1_least` (odd real primitive χ, general k)

No `# Prove2Me node` header: this is a helper file.  It contains the general-`k`
bounds on `ch07L k χ s` for `s ≥ 3`, and the least-term argument copied from the
proved `k = 3` file `entry_7_3_1_least.lean` (whose private lemmas cannot be imported).
-/
open scoped BigOperators Topology
namespace RamanujanLostNotebook.PartI
open Filter

namespace Ch721

variable {k : ℕ} {χ : ℕ → ℝ}

/-- A real character takes values in `{-1,0,1}`. -/
lemma chi_abs_le_one (hchar : ch07Character k χ) (n : ℕ) : |χ n| ≤ 1 := by
  rcases hchar.2.2.2.2.2 n with h | h | h
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num

/-- The tail `∑_{n≥2} n^{-2} ≤ 1`. -/
lemma tail_sq_le_one : (∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℝ) ^ 2) ≤ 1 := by
  apply Real.tsum_le_of_sum_range_le
  · intro n; positivity
  · intro N
    have htel : (∑ i ∈ Finset.range N,
        (1 / ((i+1 : ℕ) : ℝ) - 1 / ((i+2 : ℕ) : ℝ)))
        = 1 - 1 / ((N+1 : ℕ) : ℝ) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : ((N+1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((N+2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]
        ring
    have hle : (∑ i ∈ Finset.range N, 1 / ((i+2 : ℕ) : ℝ) ^ 2)
        ≤ ∑ i ∈ Finset.range N,
            (1 / ((i+1 : ℕ) : ℝ) - 1 / ((i+2 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hpos : (0 : ℝ) < ((i+1 : ℕ) : ℝ) * ((i+2 : ℕ) : ℝ) := by positivity
      have hi2 : (0 : ℝ) ≤ ((i+2 : ℕ) : ℝ) := by positivity
      have hle12 : ((i+1 : ℕ) : ℝ) ≤ ((i+2 : ℕ) : ℝ) := by
        exact_mod_cast (show i+1 ≤ i+2 by omega)
      have hle2 : ((i+1 : ℕ) : ℝ) * ((i+2 : ℕ) : ℝ) ≤ ((i+2 : ℕ) : ℝ)^2 :=
        (mul_le_mul_of_nonneg_right hle12 hi2).trans_eq (by ring)
      calc
        1 / ((i+2 : ℕ) : ℝ)^2 ≤ 1 / (((i+1 : ℕ) : ℝ) * ((i+2 : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le hpos hle2
        _ = 1 / ((i+1 : ℕ) : ℝ) - 1 / ((i+2 : ℕ) : ℝ) := by
          field_simp
          push_cast
          ring
    rw [htel] at hle
    have : (1 : ℝ) - 1 / ((N+1 : ℕ) : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((N+1 : ℕ) : ℝ) := by positivity
      linarith
    exact hle.trans this

/-- For `s ≥ 2`, the tail `∑_{n≥2} n^{-s} ≤ 2^{2-s}`. -/
lemma tail_bound (s : ℕ) (hs : 2 ≤ s) :
    (∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℝ) ^ s) ≤ (1/2 : ℝ) ^ (s - 2) := by
  have hs' : Summable (fun n : ℕ => 1 / ((n+2 : ℕ) : ℝ)^s) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^s) 2).2
      (Real.summable_one_div_nat_pow.mpr (by omega))
  have h2' : Summable (fun n : ℕ => 1 / ((n+2 : ℕ) : ℝ)^2) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^2) 2).2
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have hstep : ∀ n : ℕ, 1 / ((n+2 : ℕ) : ℝ)^s
      ≤ (1/2 : ℝ)^(s-2) * (1 / ((n+2 : ℕ) : ℝ)^2) := by
    intro n
    have hb : (2 : ℝ) ≤ ((n+2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n+2 by omega)
    have hb0 : (0 : ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
    have hpow : (2 : ℝ)^(s-2) ≤ ((n+2 : ℕ) : ℝ)^(s-2) :=
      pow_le_pow_left₀ (by norm_num) hb (s-2)
    have hsplit : (1 : ℝ) / ((n+2 : ℕ) : ℝ)^s
        = (1 / ((n+2 : ℕ) : ℝ)^2) * (1 / ((n+2 : ℕ) : ℝ)^(s-2)) := by
      rw [div_mul_div_comm, one_mul, ← pow_add, show 2 + (s - 2) = s by omega]
    have hinv : (1 / ((n+2 : ℕ) : ℝ)^(s-2)) ≤ (1/2 : ℝ)^(s-2) := by
      have hb2 : (0 : ℝ) < 2^(s-2) := by positivity
      calc
        1 / ((n+2 : ℕ) : ℝ)^(s-2) ≤ 1 / (2 : ℝ)^(s-2) :=
          one_div_le_one_div_of_le hb2 hpow
        _ = (1/2 : ℝ)^(s-2) := by rw [div_pow, one_pow]
    rw [hsplit]
    calc
      (1 / ((n+2 : ℕ) : ℝ)^2) * (1 / ((n+2 : ℕ) : ℝ)^(s-2))
          ≤ (1 / ((n+2 : ℕ) : ℝ)^2) * (1/2 : ℝ)^(s-2) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (1/2 : ℝ)^(s-2) * (1 / ((n+2 : ℕ) : ℝ)^2) := by ring
  have hbound : (∑' n : ℕ, 1 / ((n+2 : ℕ) : ℝ)^s)
      ≤ (1/2 : ℝ)^(s-2) * (∑' n : ℕ, 1 / ((n+2 : ℕ) : ℝ)^2) := by
    calc
      _ ≤ ∑' n : ℕ, (1/2 : ℝ)^(s-2) * (1 / ((n+2 : ℕ) : ℝ)^2) :=
        hs'.tsum_le_tsum hstep (h2'.mul_left _)
      _ = (1/2 : ℝ)^(s-2) * (∑' n : ℕ, 1 / ((n+2 : ℕ) : ℝ)^2) := by
        rw [tsum_mul_left]
  have := hbound.trans (mul_le_mul_of_nonneg_left tail_sq_le_one (by positivity))
  simpa [mul_one] using this

/-- The grouped series agrees with the ordinary series `∑_{n≥1} χ(n)/n^s`. -/
lemma ch07L_eq_series (hk : 3 ≤ k) (hchar : ch07Character k χ) (s : ℕ) (hs : 1 < s) :
    ch07L k χ s = ∑' n : ℕ, (if n = 0 then 0 else χ n / (n:ℝ)^s) := by
  haveI : NeZero k := ⟨by omega⟩
  let f : ℕ → ℝ := fun n => if n = 0 then 0 else χ n / (n:ℝ)^s
  have hg : Summable (fun n : ℕ => 1 / (n:ℝ)^s) :=
    Real.summable_one_div_nat_pow.mpr hs
  have hf : Summable f := by
    apply hg.of_norm_bounded
    intro n
    by_cases hn : n = 0
    · subst n; norm_num [f]
    · have hc := chi_abs_le_one hchar n
      simp only [f, if_neg hn, norm_div, norm_pow, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ (n:ℝ))]
      exact div_le_div_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg n) _)
  have hχ0 : χ 0 = 0 := (hchar.2.2.2.2.1 0).mpr (by simp only [Nat.gcd_zero_left]; omega)
  have hcomplex : HasSum (fun n : ℕ => (χ n : ℂ)/(n:ℂ)^s) ((∑' n, f n : ℝ) : ℂ) := by
    refine (Complex.hasSum_ofReal.mpr hf.hasSum).congr_fun ?_
    intro n
    by_cases hn : n = 0
    · subst n; simp [f, hχ0]
    · simp only [f, if_neg hn]
      push_cast
      ring
  have hlC := RNotes.P2M.PartI.Lemma731.hasSum_lTerm_of_hasSum
    (k := k) (χ := χ) hk hchar s hcomplex
  have hlR : HasSum (fun m : ℕ => ch07LTerm k χ s m) (∑' n, f n) := by
    have h := Complex.hasSum_re hlC
    simpa using h
  unfold ch07L
  exact hlR.tsum_eq

/-- Splitting off `n = 0, 1`: `ch07L k χ s = 1 + ∑_{n≥2} χ(n)/n^s`. -/
lemma ch07L_split (hk : 3 ≤ k) (hchar : ch07Character k χ) (s : ℕ) (hs : 1 < s) :
    ch07L k χ s = 1 + ∑' n : ℕ, χ (n+2) / ((n+2 : ℕ) : ℝ)^s := by
  let f : ℕ → ℝ := fun n => if n = 0 then 0 else χ n / (n:ℝ)^s
  have heq := ch07L_eq_series hk hchar s hs
  have hχ1 : χ 1 = 1 := hchar.2.1
  have hfsum : Summable f := by
    have hg : Summable (fun n : ℕ => 1 / (n:ℝ)^s) :=
      Real.summable_one_div_nat_pow.mpr hs
    apply hg.of_norm_bounded
    intro n
    by_cases hn : n = 0
    · subst n; norm_num [f]
    · have hc := chi_abs_le_one hchar n
      simp only [f, if_neg hn, norm_div, norm_pow, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ (n:ℝ))]
      exact div_le_div_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg n) _)
  have hshift : Summable (fun n : ℕ => f (n+1)) :=
    (summable_nat_add_iff 1).2 hfsum
  have hf0 : f 0 = 0 := by simp [f]
  calc
    ch07L k χ s = ∑' n, f n := heq
    _ = f 0 + ∑' n, f (n+1) := hfsum.tsum_eq_zero_add
    _ = f 0 + (f (0+1) + ∑' n, f (n+1+1)) := by rw [hshift.tsum_eq_zero_add]
    _ = 1 + ∑' n, χ (n+2) / ((n+2 : ℕ) : ℝ)^s := by
      have hf1 : f (0+1) = 1 := by simp [f, hχ1]
      have htail : (∑' n, f (n+1+1)) = ∑' n, χ (n+2) / ((n+2 : ℕ) : ℝ)^s := by
        apply tsum_congr
        intro n
        rw [show n+1+1 = n+2 by omega]
        simp [f]
      rw [hf0, hf1, htail]
      ring

/-- Summability of the shifted absolute series. -/
lemma summable_abs_chi_shift (hchar : ch07Character k χ) (s : ℕ) (hs : 1 < s) :
    Summable (fun n : ℕ => |χ (n+2) / ((n+2 : ℕ) : ℝ)^s|) := by
  have hg : Summable (fun n : ℕ => 1 / ((n+2 : ℕ) : ℝ)^s) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^s) 2).2
      (Real.summable_one_div_nat_pow.mpr hs)
  apply hg.of_norm_bounded
  intro n
  have hc := chi_abs_le_one hchar (n+2)
  have hden : (0 : ℝ) ≤ ((n+2 : ℕ) : ℝ)^s := pow_nonneg (Nat.cast_nonneg (n+2)) _
  simpa only [Real.norm_eq_abs, abs_div, abs_of_nonneg hden, abs_abs]
    using div_le_div_of_nonneg_right hc hden

/-- `∑_{n≥2} |χ(n)|/n^s ≤ ∑_{n≥2} n^{-s}`. -/
lemma tsum_abs_chi_shift_le (hchar : ch07Character k χ) (s : ℕ) (hs : 1 < s) :
    (∑' n : ℕ, |χ (n+2) / ((n+2 : ℕ) : ℝ)^s|)
      ≤ ∑' n : ℕ, 1 / ((n+2 : ℕ) : ℝ)^s := by
  have hg : Summable (fun n : ℕ => 1 / ((n+2 : ℕ) : ℝ)^s) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^s) 2).2
      (Real.summable_one_div_nat_pow.mpr hs)
  exact (summable_abs_chi_shift hchar s hs).tsum_le_tsum (fun n => by
    have hc := chi_abs_le_one hchar (n+2)
    have hden : (0 : ℝ) ≤ ((n+2 : ℕ) : ℝ)^s := pow_nonneg (Nat.cast_nonneg (n+2)) _
    rw [abs_div, abs_of_nonneg hden]
    exact div_le_div_of_nonneg_right hc hden) hg

/-- Triangle inequality for the shifted series. -/
lemma abs_tsum_chi_shift_le (hchar : ch07Character k χ) (s : ℕ) (hs : 1 < s) :
    |∑' n : ℕ, χ (n+2) / ((n+2 : ℕ) : ℝ)^s|
      ≤ ∑' n : ℕ, 1 / ((n+2 : ℕ) : ℝ)^s := by
  have h1 : |∑' n : ℕ, χ (n+2) / ((n+2 : ℕ) : ℝ)^s|
      ≤ ∑' n : ℕ, |χ (n+2) / ((n+2 : ℕ) : ℝ)^s| := by
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun n : ℕ => χ (n+2) / ((n+2 : ℕ) : ℝ)^s)
        (summable_abs_chi_shift hchar s hs)
  exact h1.trans (tsum_abs_chi_shift_le hchar s hs)

/-- For `s ≥ 3`, `1/2 ≤ ch07L k χ s`. -/
lemma ch07L_lower (hk : 3 ≤ k) (hchar : ch07Character k χ) (s : ℕ) (hs : 3 ≤ s) :
    (1/2 : ℝ) ≤ ch07L k χ s := by
  have hs' : 1 < s := by omega
  have hsplit := ch07L_split hk hchar s hs'
  have habs := abs_tsum_chi_shift_le hchar s hs'
  have htail := tail_bound s (by omega)
  have htail' : ∑' n : ℕ, 1 / ((n+2 : ℕ) : ℝ)^s ≤ 1/2 := by
    calc
      _ ≤ (1/2 : ℝ)^(s-2) := htail
      _ ≤ (1/2 : ℝ)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1/2 := by norm_num
  have habs' : |∑' n : ℕ, χ (n+2) / ((n+2 : ℕ) : ℝ)^s| ≤ 1/2 := habs.trans htail'
  rw [hsplit]
  have := neg_le_of_abs_le habs'
  linarith

/-- `ch07L k χ (s+2) → 1` as `s → ∞`. -/
lemma ch07L_limit (hk : 3 ≤ k) (hchar : ch07Character k χ) :
    Tendsto (fun s : ℕ => ch07L k χ (s+2)) atTop (𝓝 1) := by
  have hz : Tendsto (fun s : ℕ => (1/2 : ℝ)^s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hbound (s : ℕ) : ch07L k χ (s+2) ≤ 1 + (1/2 : ℝ)^s := by
    have hsplit := ch07L_split hk hchar (s+2) (by omega)
    have habs := abs_tsum_chi_shift_le hchar (s+2) (by omega)
    have htail : ∑' n : ℕ, 1 / ((n+2 : ℕ) : ℝ)^(s+2) ≤ (1/2 : ℝ)^s := by
      calc
        _ ≤ (1/2 : ℝ)^((s+2)-2) := tail_bound (s+2) (by omega)
        _ = (1/2 : ℝ)^s := by rw [Nat.add_sub_cancel]
    have habs' := habs.trans htail
    rw [hsplit]
    linarith [le_of_abs_le habs']
  have hlow (s : ℕ) : (1 : ℝ) ≤ ch07L k χ (s+2) + (1/2 : ℝ)^s := by
    have hsplit := ch07L_split hk hchar (s+2) (by omega)
    have habs := abs_tsum_chi_shift_le hchar (s+2) (by omega)
    have htail : ∑' n : ℕ, 1 / ((n+2 : ℕ) : ℝ)^(s+2) ≤ (1/2 : ℝ)^s := by
      calc
        _ ≤ (1/2 : ℝ)^((s+2)-2) := tail_bound (s+2) (by omega)
        _ = (1/2 : ℝ)^s := by rw [Nat.add_sub_cancel]
    have habs' := habs.trans htail
    rw [hsplit]
    linarith [neg_le_of_abs_le habs']
  have hlim : Tendsto (fun s : ℕ => 1 + (1/2 : ℝ)^s) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hz :
      Tendsto (fun s : ℕ => 1 + (1/2 : ℝ)^s) atTop (𝓝 (1 + 0)))
  have hlim' : Tendsto (fun s : ℕ => 1 - (1/2 : ℝ)^s) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hz :
      Tendsto (fun s : ℕ => 1 - (1/2 : ℝ)^s) atTop (𝓝 (1 - 0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim' hlim
  · filter_upwards with s
    linarith [hlow s]
  · exact Eventually.of_forall hbound


noncomputable def e721g (s m : ℕ) : ℝ :=
  1 / ((m + 1 : ℕ) : ℝ) ^ s

theorem e721g_sum (s : ℕ) (hs : 1 < s) : Summable (e721g s) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s) :=
    Real.summable_one_div_nat_pow.mpr hs
  exact (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ s) 1).2 h

theorem e721zeta_ge (s : ℕ) (hs : 1 < s) : 1 ≤ ch07Zeta s := by
  change 1 ≤ ∑' m, e721g s m
  have h := (e721g_sum s hs).sum_le_tsum ({0} : Finset ℕ)
    (fun m _ => by unfold e721g; positivity)
  simpa [e721g] using h

theorem e721zeta_limit :
    Tendsto (fun s : ℕ => ch07Zeta (s + 2)) atTop (𝓝 1) := by
  let C : ℝ := ∑' m : ℕ, e721g 2 (m + 1)
  have hC : Summable (fun m : ℕ => e721g 2 (m + 1)) :=
    (summable_nat_add_iff 1).2 (e721g_sum 2 (by decide))
  have hbound (s : ℕ) : ch07Zeta (s + 2) ≤ 1 + (1 / 2 : ℝ) ^ s * C := by
    have htail : Summable (fun m : ℕ => e721g (s + 2) (m + 1)) :=
      (summable_nat_add_iff 1).2 (e721g_sum (s + 2) (by omega))
    have hp (m : ℕ) :
        e721g (s + 2) (m + 1) ≤ (1 / 2 : ℝ) ^ s * e721g 2 (m + 1) := by
      let b : ℝ := ((m + 1 + 1 : ℕ) : ℝ)
      have hb : 2 ≤ b := by
        dsimp [b]
        exact_mod_cast (show 2 ≤ m + 1 + 1 by omega)
      have hb0 : 0 < b := by linarith
      have hi : 1 / b ≤ (1 / 2 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) hb
      change 1 / b ^ (s + 2) ≤ (1 / 2 : ℝ) ^ s * (1 / b ^ 2)
      calc
        _ = (1 / b) ^ s * (1 / b ^ 2) := by
          rw [div_pow, one_pow, pow_add]
          field_simp [hb0.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hi s) (by positivity)
    have hh := htail.tsum_le_tsum hp (hC.mul_left ((1 / 2 : ℝ) ^ s))
    rw [tsum_mul_left] at hh
    change ch07Zeta (s + 2) ≤ 1 + (1 / 2 : ℝ) ^ s * C
    change (∑' m, e721g (s + 2) m) ≤ _
    rw [(e721g_sum (s + 2) (by omega)).tsum_eq_zero_add]
    have h0 : e721g (s + 2) 0 = 1 := by simp [e721g]
    rw [h0]
    exact add_le_add_right hh 1
  have ht : Tendsto (fun s : ℕ => (1 / 2 : ℝ) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : Tendsto (fun s : ℕ => 1 + (1 / 2 : ℝ) ^ s * C) atTop (𝓝 1) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds.add (ht.mul_const C) :
        Tendsto (fun s : ℕ => 1 + (1 / 2 : ℝ) ^ s * C) atTop (𝓝 (1 + 0 * C)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun s => e721zeta_ge (s + 2) (by omega))
    (Eventually.of_forall hbound)

def e721K (n : ℕ) : ℕ := 2 * n + 2

noncomputable def e721w (k : ℕ) (χ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ch07Zeta (e721K n) * ch07L k χ (e721K n + 1)

theorem e721w_lower (hk : 3 ≤ k) (hchar : ch07Character k χ) (n : ℕ) :
    (1 / 2 : ℝ) ≤ e721w k χ n := by
  have hz := e721zeta_ge (e721K n) (by unfold e721K; omega)
  have hL := ch07L_lower hk hchar (e721K n + 1) (by unfold e721K; omega)
  unfold e721w
  calc
    _ = 1 * (1 / 2 : ℝ) := by ring
    _ ≤ _ := mul_le_mul hz hL (by norm_num) (by linarith)

theorem e721w_limit (hk : 3 ≤ k) (hchar : ch07Character k χ) :
    Tendsto (e721w k χ) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    omega
  have h1 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    omega
  change Tendsto (fun n : ℕ =>
    ch07Zeta (2 * n + 2) * ch07L k χ (2 * n + 2 + 1)) atTop (𝓝 1)
  simpa only [Function.comp_def, one_mul,
    show ∀ n : ℕ, 2 * n + 1 + 2 = 2 * n + 2 + 1 by intro n; omega] using
      (e721zeta_limit.comp h0).mul ((ch07L_limit hk hchar).comp h1)

noncomputable def e721base (t : ℝ) (n : ℕ) : ℝ :=
  ((2 * n + 1).factorial : ℝ) / t ^ e721K n

theorem e721base_pos (t : ℝ) (ht : 0 < t) (n : ℕ) :
    0 < e721base t n := by
  unfold e721base
  exact div_pos (by exact_mod_cast Nat.factorial_pos (2 * n + 1)) (pow_pos ht _)

theorem e721base_succ (t : ℝ) (ht : 0 < t) (n : ℕ) :
    e721base t (n + 1) =
      e721base t n * ((e721K n : ℝ) * ((e721K n : ℝ) + 1) / t ^ 2) := by
  unfold e721base e721K
  rw [show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ,
    show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega, pow_add]
  push_cast
  field_simp [ht.ne'] <;> ring

theorem e721base_growth (t : ℝ) (ht : 0 < t) :
    Tendsto (e721base t) atTop atTop := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * t ^ 2)
  have hr (m : ℕ) : (2 : ℝ) ≤
      (e721K (m + N) : ℝ) * ((e721K (m + N) : ℝ) + 1) / t ^ 2 := by
    have hk : (N : ℝ) ≤ (e721K (m + N) : ℝ) := by
      exact_mod_cast (show N ≤ e721K (m + N) by unfold e721K; omega)
    have hk0 : 0 ≤ (e721K (m + N) : ℝ) := by positivity
    have hh := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ (e721K (m + N) : ℝ) + 1 by linarith) hk0
    apply (le_div_iff₀ (pow_pos ht 2)).2
    nlinarith only [hh, hk, hN]
  have hbound (m : ℕ) : e721base t N * (2 : ℝ) ^ m ≤ e721base t (m + N) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, show m + 1 + N = m + N + 1 by omega, e721base_succ t ht]
      rw [← mul_assoc]
      exact mul_le_mul ih (hr m) (by norm_num) (e721base_pos t ht (m + N)).le
  apply (tendsto_add_atTop_iff_nat N).1
  apply tendsto_atTop.2
  intro b
  have hpow : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [tendsto_atTop.1 hpow (b / e721base t N)] with m hm
  have hh := (div_le_iff₀ (e721base_pos t ht N)).1 hm
  calc
    b ≤ (2 : ℝ) ^ m * e721base t N := hh
    _ = e721base t N * (2 : ℝ) ^ m := mul_comm _ _
    _ ≤ _ := hbound m

noncomputable def e721weighted (w : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  w n * e721base t n

theorem e721min_exists (w : ℕ → ℝ) (hw : ∀ n, (1 / 2 : ℝ) ≤ w n)
    (t : ℝ) (ht : 0 < t) :
    ∃ n : ℕ, ∀ m : ℕ, e721weighted w t n ≤ e721weighted w t m := by
  have hg : Tendsto (e721weighted w t) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 (e721base_growth t ht) (2 * b)] with m hm
    have h := mul_le_mul_of_nonneg_right (hw m) (e721base_pos t ht m).le
    unfold e721weighted
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hg (e721weighted w t 0))
  obtain ⟨i, _hi_mem, hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (N + 1)))
    (fun j : Fin (N + 1) => e721weighted w t j) Finset.univ_nonempty
  refine ⟨i.val, fun m => ?_⟩
  by_cases hm : m < N + 1
  · exact hi ⟨m, hm⟩ (Finset.mem_univ _)
  · exact (hi ⟨0, by omega⟩ (Finset.mem_univ _)).trans (hN m (by omega))

noncomputable def e721index (w : ℕ → ℝ) (hw : ∀ n, (1 / 2 : ℝ) ≤ w n)
    (t : ℝ) : ℕ :=
  if ht : 0 < t then Classical.choose (e721min_exists w hw t ht) else 0

theorem e721index_spec (w : ℕ → ℝ) (hw : ∀ n, (1 / 2 : ℝ) ≤ w n)
    (t : ℝ) (ht : 0 < t) (m : ℕ) :
    e721weighted w t (e721index w hw t) ≤ e721weighted w t m := by
  rw [e721index, dif_pos ht]
  exact Classical.choose_spec (e721min_exists w hw t ht) m

theorem e721index_limit (w : ℕ → ℝ) (hw : ∀ n, (1 / 2 : ℝ) ≤ w n) :
    Tendsto (e721index w hw) atTop atTop := by
  have hp (n : ℕ) : 0 < w n := lt_of_lt_of_le (by norm_num) (hw n)
  have hstep (n : ℕ) : ∀ᶠ t : ℝ in atTop,
      e721weighted w t (n + 1) < e721weighted w t n := by
    let C : ℝ := w (n + 1) * ((e721K n : ℝ) * ((e721K n : ℝ) + 1))
    filter_upwards [eventually_gt_atTop (max 1 (C / w n))] with t ht
    have ht1 : 1 < t := (le_max_left _ _).trans_lt ht
    have ht0 : 0 < t := by linarith
    have hc : C < t * w n :=
      (div_lt_iff₀ (hp n)).1 ((le_max_right _ _).trans_lt ht)
    have hsq : t ≤ t ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ t - 1 by linarith) ht0.le]
    have hct : C < w n * t ^ 2 := by
      calc
        C < t * w n := hc
        _ = w n * t := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (hp n).le
    calc
      e721weighted w t (n + 1) = e721base t n * (C / t ^ 2) := by
        unfold e721weighted C
        rw [e721base_succ t ht0]
        ring
      _ < e721base t n * w n := mul_lt_mul_of_pos_left
        ((div_lt_iff₀ (pow_pos ht0 2)).2 hct) (e721base_pos t ht0 n)
      _ = e721weighted w t n := by unfold e721weighted; ring
  apply tendsto_atTop.2
  intro N
  induction N with
  | zero => exact Eventually.of_forall fun t => Nat.zero_le _
  | succ N ih =>
    filter_upwards [ih, hstep N, eventually_gt_atTop (0 : ℝ)] with t hn hs ht
    by_contra! hbad
    have he : e721index w hw t = N := by omega
    have hm := e721index_spec w hw t ht (N + 1)
    rw [he] at hm
    exact (not_lt_of_ge hm) hs

noncomputable def e721bi (t : ℝ) : ℕ :=
  e721index (fun _ => 1) (by intro n; norm_num) t

noncomputable def e721ai (k : ℕ) (χ : ℕ → ℝ) (hk : 3 ≤ k) (hchar : ch07Character k χ)
    (t : ℝ) : ℕ :=
  e721index (e721w k χ) (e721w_lower hk hchar) t

theorem e721bi_spec (t : ℝ) (ht : 0 < t) (m : ℕ) :
    e721base t (e721bi t) ≤ e721base t m := by
  simpa only [e721bi, e721weighted, one_mul] using
    e721index_spec (fun _ => 1) (by intro n; norm_num) t ht m

theorem e721bi_close (t : ℝ) (ht : 0 < t) :
    |(e721K (e721bi t) : ℝ) - t| ≤ 2 := by
  let n := e721bi t
  let k : ℝ := e721K n
  have hk : 0 < k := by dsimp [k, e721K]; positivity
  have hmin := e721bi_spec t ht (n + 1)
  change e721base t n ≤ e721base t (n + 1) at hmin
  rw [e721base_succ t ht] at hmin
  have hrat : 1 ≤ k * (k + 1) / t ^ 2 := by
    apply le_of_mul_le_mul_left ?_ (e721base_pos t ht n)
    simpa only [mul_one, k] using hmin
  have hlow : t ^ 2 ≤ k * (k + 1) := by
    simpa only [one_mul] using (le_div_iff₀ (pow_pos ht 2)).1 hrat
  have hleft : t ≤ k + 1 := by
    by_contra! hh
    have hh' := mul_pos (sub_pos.mpr hh) (show 0 < t + (k + 1) by positivity)
    nlinarith [hh', hk]
  have hright : k ≤ t + 2 := by
    by_cases hz : e721bi t = 0
    · have hk0 : k = 2 := by
        change (e721K (e721bi t) : ℝ) = 2
        rw [hz]
        norm_num [e721K]
      rw [hk0]
      linarith
    · obtain ⟨m, hnm⟩ : ∃ m : ℕ, e721bi t = m + 1 :=
        ⟨e721bi t - 1, by omega⟩
      have hm := e721bi_spec t ht m
      rw [hnm, e721base_succ t ht] at hm
      have hrat' : (e721K m : ℝ) * ((e721K m : ℝ) + 1) / t ^ 2 ≤ 1 := by
        apply le_of_mul_le_mul_left ?_ (e721base_pos t ht m)
        simpa only [mul_one] using hm
      have hh := (div_le_iff₀ (pow_pos ht 2)).1 hrat'
      have hk' : k = (e721K m : ℝ) + 2 := by
        change (e721K (e721bi t) : ℝ) = (e721K m : ℝ) + 2
        rw [hnm]
        unfold e721K
        push_cast <;> ring
      by_contra! h
      have hh' := mul_pos (show 0 < (e721K m : ℝ) - t by linarith)
        (show 0 < (e721K m : ℝ) + t by positivity)
      have hkm : 0 ≤ (e721K m : ℝ) := by positivity
      nlinarith [hh', hkm]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem e721one_lower (n : ℕ) : (1 / 2 : ℝ) ≤ (fun _ : ℕ => (1 : ℝ)) n := by
  norm_num

noncomputable def e721model (t : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt t * Real.exp (-t)

theorem e721model_pos (t : ℝ) (ht : 0 < t) : 0 < e721model t := by
  unfold e721model
  positivity

theorem e721saddle_bounds (t k : ℝ) (ht : 0 < t) (hk : 0 < k) :
    0 ≤ k * Real.log (k / t) - k + t ∧
      k * Real.log (k / t) - k + t ≤ (k - t) ^ 2 / t := by
  have h1 := mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (div_pos hk ht)) hk.le
  rw [inv_div] at h1
  have he : k * (1 - t / k) = k - t := by field_simp [hk.ne'] <;> ring
  rw [he] at h1
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hk ht)) hk.le
  have he' : k * (k / t - 1) - k + t = (k - t) ^ 2 / t := by
    field_simp [ht.ne'] <;> ring
  constructor
  · linarith
  · rw [← he']
    linarith

theorem e721stirling_eq (t : ℝ) (ht : 0 < t) (n : ℕ) :
    e721base t n / e721model t =
      (Stirling.stirlingSeq (e721K n) / Real.sqrt Real.pi) *
        Real.sqrt (t / (e721K n : ℝ)) *
        Real.exp ((e721K n : ℝ) * Real.log ((e721K n : ℝ) / t) -
          (e721K n : ℝ) + t) := by
  let k := e721K n
  have hk : (0 : ℝ) < (k : ℝ) := by dsimp [k, e721K]; positivity
  have hkN : k = (2 * n + 1) + 1 := by dsimp [k, e721K] <;> omega
  have hfac : ((2 * n + 1).factorial : ℝ) = (k.factorial : ℝ) / (k : ℝ) := by
    have hf : (k.factorial : ℝ) =
        (k : ℝ) * ((2 * n + 1).factorial : ℝ) := by
      rw [hkN] <;> exact_mod_cast (Nat.factorial_succ (2 * n + 1))
    apply (eq_div_iff hk.ne').2
    rw [hf] <;> ring
  have hpow : (((k : ℝ) / Real.exp 1) ^ k) / t ^ k =
      Real.exp ((k : ℝ) * Real.log ((k : ℝ) / t) - (k : ℝ)) := by
    rw [← div_pow]
    have he : Real.exp (Real.log ((k : ℝ) / t) - 1) =
        ((k : ℝ) / Real.exp 1) / t := by
      rw [Real.exp_sub, Real.exp_log (div_pos hk ht)]
      ring
    rw [← he, ← Real.exp_nat_mul]
    congr 1
    ring
  have hsqrt : Real.sqrt (2 * (k : ℝ)) / (k : ℝ) =
      Real.sqrt 2 / Real.sqrt (k : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
      Real.mul_self_sqrt hk.le
    calc
      Real.sqrt 2 * Real.sqrt (k : ℝ) / (k : ℝ) =
          Real.sqrt 2 * Real.sqrt (k : ℝ) /
            (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by rw [hs]
      _ = _ := by field_simp [(Real.sqrt_pos.2 hk).ne'] <;> ring
  have hb : e721base t n = Stirling.stirlingSeq k *
      (Real.sqrt 2 / Real.sqrt (k : ℝ)) *
      Real.exp ((k : ℝ) * Real.log ((k : ℝ) / t) - (k : ℝ)) := by
    change ((2 * n + 1).factorial : ℝ) / t ^ k = _
    rw [hfac, ← hsqrt, ← hpow, Stirling.stirlingSeq]
    field_simp [ht.ne', hk.ne', (Real.sqrt_pos.2 (show 0 < 2 * (k : ℝ) by positivity)).ne',
      (Real.exp_pos 1).ne'] <;> ring
  change e721base t n / e721model t =
    (Stirling.stirlingSeq k / Real.sqrt Real.pi) * Real.sqrt (t / (k : ℝ)) *
      Real.exp ((k : ℝ) * Real.log ((k : ℝ) / t) - (k : ℝ) + t)
  rw [hb, e721model, Real.sqrt_div ht.le, Real.exp_add, Real.exp_neg]
  field_simp [ht.ne', hk.ne', (Real.sqrt_pos.2 ht).ne', (Real.sqrt_pos.2 hk).ne',
    (Real.sqrt_pos.2 Real.pi_pos).ne',
    (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne',
    (Real.exp_pos t).ne'] <;> ring

theorem e721base_limit :
    Tendsto (fun t : ℝ => e721base t (e721bi t) / e721model t) atTop (𝓝 1) := by
  let k : ℝ → ℕ := fun t => e721K (e721bi t)
  have hi : Tendsto e721bi atTop atTop := e721index_limit (fun _ => 1) e721one_lower
  have hkTop : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [tendsto_atTop.1 hi N] with t ht
    dsimp [k, e721K]
    omega
  have hInv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h2 : Tendsto (fun t : ℝ => 2 / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (2 : ℝ)
  have h4 : Tendsto (fun t : ℝ => 4 / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (4 : ℝ)
  have hlow : Tendsto (fun t : ℝ => 1 - 2 / t) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub h2 :
        Tendsto (fun t : ℝ => 1 - 2 / t) atTop (𝓝 (1 - 0)))
  have hhigh : Tendsto (fun t : ℝ => 1 + 2 / t) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add h2 :
        Tendsto (fun t : ℝ => 1 + 2 / t) atTop (𝓝 (1 + 0)))
  have hkrel : Tendsto (fun t : ℝ => (k t : ℝ) / t) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hc := (abs_le.mp (e721bi_close t ht)).1
      change -(2 : ℝ) ≤ (k t : ℝ) - t at hc
      apply (le_div_iff₀ ht).2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ ht.ne']
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hc := (abs_le.mp (e721bi_close t ht)).2
      change (k t : ℝ) - t ≤ 2 at hc
      apply (div_le_iff₀ ht).2
      rw [add_mul, one_mul, div_mul_cancel₀ _ ht.ne']
      linarith
  have hroot : Tendsto (fun t : ℝ => Real.sqrt (t / (k t : ℝ))) atTop (𝓝 1) := by
    have hh : Tendsto (fun t : ℝ => t / (k t : ℝ)) atTop (𝓝 1) := by
      simpa only [inv_div, inv_one] using hkrel.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    simpa only [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hh
  let E : ℝ → ℝ := fun t => (k t : ℝ) * Real.log ((k t : ℝ) / t) - (k t : ℝ) + t
  have hE : Tendsto E atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (e721saddle_bounds t (k t) ht (by dsimp [k, e721K]; positivity)).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hc := abs_le.mp (e721bi_close t ht)
      have hc1 : -(2 : ℝ) ≤ (k t : ℝ) - t := hc.1
      have hc2 : (k t : ℝ) - t ≤ 2 := hc.2
      have hsq : ((k t : ℝ) - t) ^ 2 ≤ 4 := by
        nlinarith [mul_nonneg (show 0 ≤ 2 - ((k t : ℝ) - t) by linarith)
          (show 0 ≤ 2 + ((k t : ℝ) - t) by linarith)]
      exact ((e721saddle_bounds t (k t) ht (by dsimp [k, e721K]; positivity)).2).trans
        (div_le_div_of_nonneg_right hsq ht.le)
  have hexp : Tendsto (fun t : ℝ => Real.exp (E t)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hE
  have hs : Tendsto (fun t : ℝ => Stirling.stirlingSeq (k t) / Real.sqrt Real.pi)
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, div_self (Real.sqrt_pos.2 Real.pi_pos).ne'] using
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hkTop).div_const (Real.sqrt Real.pi)
  have hh := (hs.mul hroot).mul hexp
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (e721stirling_eq t ht (e721bi t)).symm

theorem e721weighted_limit (hk : 3 ≤ k) (hchar : ch07Character k χ) :
    Tendsto (fun t : ℝ => e721weighted (e721w k χ) t
      (e721ai k χ hk hchar t) / e721model t) atTop (𝓝 1) := by
  have ha : Tendsto (e721ai k χ hk hchar) atTop atTop :=
    e721index_limit (e721w k χ) (e721w_lower hk hchar)
  have hb : Tendsto e721bi atTop atTop := e721index_limit (fun _ => 1) e721one_lower
  have hl := (e721w_limit hk hchar).comp ha |>.mul e721base_limit
  have hu := (e721w_limit hk hchar).comp hb |>.mul e721base_limit
  simp only [Function.comp_apply, one_mul] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := mul_le_mul_of_nonneg_left (e721bi_spec t ht (e721ai k χ hk hchar t))
      (show 0 ≤ e721w k χ (e721ai k χ hk hchar t) by
        linarith [e721w_lower hk hchar (e721ai k χ hk hchar t)])
    simpa only [e721weighted, mul_div_assoc] using
      div_le_div_of_nonneg_right h (e721model_pos t ht).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := e721index_spec (e721w k χ) (e721w_lower hk hchar) t ht (e721bi t)
    simpa only [e721ai, e721weighted, mul_div_assoc] using
      div_le_div_of_nonneg_right h (e721model_pos t ht).le

noncomputable def e721B (k : ℕ) : ℝ := 2 * Real.pi / Real.sqrt k
noncomputable def e721T (k : ℕ) (x : ℝ) : ℝ := e721B k ^ 2 / x
noncomputable def e721A (k : ℕ) : ℝ := 4 / e721B k

theorem e721B_pos (k : ℕ) (hk : 3 ≤ k) : 0 < e721B k := by
  unfold e721B
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact div_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.2 hk0)

theorem e721A_pos (k : ℕ) (hk : 3 ≤ k) : 0 < e721A k :=
  div_pos (by norm_num) (e721B_pos k hk)

theorem e721T_pos (k : ℕ) (hk : 3 ≤ k) (x : ℝ) (hx : 0 < x) : 0 < e721T k x := by
  unfold e721T
  exact div_pos (pow_pos (e721B_pos k hk) 2) hx

theorem e721term_eq (hk : 3 ≤ k) (hchar : ch07Character k χ) (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ch07Coefficient k χ (2 * n + 2) * x ^ (2 * n + 2) =
      e721A k * e721weighted (e721w k χ) (e721T k x) n := by
  have hG : Real.Gamma (e721K n : ℝ) = ((2 * n + 1).factorial : ℝ) := by
    rw [show e721K n = (2 * n + 1) + 1 by unfold e721K; omega, Nat.cast_add, Nat.cast_one]
    exact Real.Gamma_nat_eq_factorial (2 * n + 1)
  change ch07Coefficient k χ (e721K n) * x ^ e721K n = _
  unfold ch07Coefficient e721A e721weighted e721w e721base e721T
  change 4 * Real.Gamma (e721K n : ℝ) * ch07Zeta (e721K n) *
      ch07L k χ (e721K n + 1) / (2 * Real.pi / Real.sqrt (k:ℝ)) ^ (2 * e721K n + 1) *
        x ^ e721K n = _
  rw [hG, show 2 * Real.pi / Real.sqrt (k : ℝ) = e721B k from rfl]
  have hB : e721B k ≠ 0 := (e721B_pos k hk).ne'
  have hxne : x ≠ 0 := hx.ne'
  have hp : e721B k ^ (2 * e721K n) ≠ 0 := pow_ne_zero _ hB
  have hq : x ^ e721K n ≠ 0 := pow_ne_zero _ hxne
  have hqr : e721B k ^ (2 * e721K n) / x ^ e721K n ≠ 0 := div_ne_zero hp hq
  have htpow : (e721B k ^ 2 / x) ^ e721K n =
      e721B k ^ (2 * e721K n) / x ^ e721K n := by
    rw [div_pow, ← pow_mul]
  rw [htpow, show e721B k ^ (2 * e721K n + 1) =
      e721B k ^ (2 * e721K n) * e721B k from pow_succ _ _]
  field_simp [hB, hxne, hp, hq, hqr]

theorem e721least_eq (hk : 3 ≤ k) (hchar : ch07Character k χ) (x : ℝ) (hx : 0 < x) :
    ch07LeastTerm k χ x = e721A k *
      e721weighted (e721w k χ) (e721T k x) (e721ai k χ hk hchar (e721T k x)) := by
  let f : ℕ → ℝ := fun n =>
    ch07Coefficient k χ (2 * n + 2) * x ^ (2 * n + 2)
  let n := e721ai k χ hk hchar (e721T k x)
  have hmin (m : ℕ) : f n ≤ f m := by
    dsimp only [f]
    rw [e721term_eq hk hchar x hx, e721term_eq hk hchar x hx]
    exact mul_le_mul_of_nonneg_left
      (e721index_spec (e721w k χ) (e721w_lower hk hchar) (e721T k x) (e721T_pos k hk x hx) m)
        (e721A_pos k hk).le
  have hbb : BddBelow (Set.range f) := ⟨f n, by
    rintro _ ⟨m, rfl⟩
    exact hmin m⟩
  change sInf (Set.range f) = _
  have he : sInf (Set.range f) = f n := by
    apply le_antisymm (csInf_le hbb ⟨n, rfl⟩)
    apply le_csInf (Set.range_nonempty f)
    rintro _ ⟨m, rfl⟩
    exact hmin m
  rw [he]
  exact e721term_eq hk hchar x hx n

theorem e721model_eq (hk : 3 ≤ k) (x : ℝ) (hx : 0 < x) :
    e721A k * e721model (e721T k x) =
      (k : ℝ) / Real.pi * Real.sqrt (2 * x / Real.pi) *
        Real.exp (-4 * Real.pi ^ 2 / ((k : ℝ) * x)) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hB2 : e721B k ^ 2 = 4 * Real.pi ^ 2 / (k : ℝ) := by
    unfold e721B
    rw [div_pow, Real.sq_sqrt hk0.le]
    ring
  have hT : e721T k x = 4 * Real.pi ^ 2 / ((k : ℝ) * x) := by
    unfold e721T
    rw [hB2]
    ring
  have hroot : Real.sqrt (e721T k x) = e721B k / Real.sqrt x := by
    unfold e721T
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (e721B_pos k hk).le]
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have hpiS : Real.sqrt Real.pi / Real.pi = 1 / Real.sqrt Real.pi := by
    field_simp [hpi0, hsp]
    first | exact Real.mul_self_sqrt Real.pi_pos.le | nlinarith [Real.sq_sqrt Real.pi_pos.le]
  have hscale : e721A k * (Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt (e721T k x)) =
      (k : ℝ) / Real.pi * Real.sqrt (2 * x / Real.pi) := by
    rw [hroot, e721A]
    calc
      _ = 4 * (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt x) / e721B k ^ 2 := by
        field_simp [(e721B_pos k hk).ne', hsx]
      _ = ((k : ℝ) / Real.pi) * (Real.sqrt 2 * Real.sqrt x * (Real.sqrt Real.pi / Real.pi)) := by
        rw [hB2]
        field_simp [hpi0]
      _ = _ := by
        rw [hpiS, Real.sqrt_div (by positivity : 0 ≤ 2 * x),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring
  unfold e721model
  rw [← mul_assoc, hscale, hT]
  congr 1
  congr 1
  ring

theorem e721least (hk : 3 ≤ k) (hchar : ch07Character k χ) :
    (∀ x : ℝ, 0 < x → 0 < ch07LeastTerm k χ x ∧
      ∃ n : ℕ, ch07LeastTerm k χ x =
        ch07Coefficient k χ (2 * n + 2) * x ^ (2 * n + 2)) ∧
    Filter.Tendsto
      (fun x : ℝ => ch07LeastTerm k χ x /
        ((k : ℝ) / Real.pi * Real.sqrt (2 * x / Real.pi) *
          Real.exp (-4 * Real.pi ^ 2 / ((k : ℝ) * x))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  constructor
  · intro x hx
    have ht := e721T_pos k hk x hx
    let n := e721ai k χ hk hchar (e721T k x)
    have hpos : 0 < e721w k χ n := lt_of_lt_of_le (by norm_num) (e721w_lower hk hchar n)
    refine ⟨?_, n, ?_⟩
    · rw [e721least_eq hk hchar x hx]
      exact mul_pos (e721A_pos k hk) (mul_pos hpos (e721base_pos _ ht n))
    · rw [e721least_eq hk hchar x hx, e721term_eq hk hchar x hx]
  · have hT : Tendsto (e721T k) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop := by
      apply tendsto_atTop.2
      intro M
      have hi : Tendsto (fun x : ℝ => x⁻¹)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop := tendsto_inv_nhdsGT_zero
      filter_upwards [tendsto_atTop.1 hi (M / e721B k ^ 2)] with x hx
      have hh := (div_le_iff₀ (pow_pos (e721B_pos k hk) 2)).1 hx
      unfold e721T
      rw [div_eq_mul_inv]
      simpa only [mul_comm] using hh
    have h := (e721weighted_limit hk hchar).comp hT
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    change e721weighted (e721w k χ) (e721T k x) (e721ai k χ hk hchar (e721T k x)) /
        e721model (e721T k x) = _
    rw [e721least_eq hk hchar x hx0, ← e721model_eq hk x hx0]
    field_simp [(e721A_pos k hk).ne', (e721model_pos _ (e721T_pos k hk x hx0)).ne'] <;> ring


end Ch721
end RamanujanLostNotebook.PartI


