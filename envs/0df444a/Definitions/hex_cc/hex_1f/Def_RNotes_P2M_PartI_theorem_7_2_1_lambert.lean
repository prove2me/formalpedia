-- Prove2me | Definitions.hex_cc.hex_1f.Def_RNotes_P2M_PartI_theorem_7_2_1_lambert
-- name    : RNotes_P2M_PartI_theorem_7_2_1_lambert
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:05:07.998905+00:00
-- url     : https://prove2.me/theorems/cc1f0836-955b-5c8f-982d-5e1e28750822
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_7_2_1_lambert
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_7_2_1_lambert` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_7_2_1_lambert of the rnote repository at 4d5ddaa8.

import Mathlib
import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_83.hex_35.Def_RamanujanLostNotebook_PartI_ch07_ch07OddG
import Definitions.hex_d6.hex_4b.Def_RamanujanLostNotebook_PartI_ch07_ch07Poch
import Definitions.hex_8d.hex_29.Def_RamanujanLostNotebook_PartI_ch07_ch07Product
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_0b.hex_04.Def_RNotes_P2M_PartI_theorem_7_2_1_kernel

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The Lambert-series half of Theorem 7.2.1 (general odd `k`)

Helper file (no Prove2Me node header), imported by `theorem_7_2_1_expansion`.
The generic log-product lemmas are adapted from `entry_7_3_1_expansion.lean`
(private `p731_*` lemmas) to arbitrary `k ≥ 3`.
-/

noncomputable section
open Filter Asymptotics
open scoped BigOperators
namespace RamanujanLostNotebook.PartI

namespace Ch721Lambert

open RamanujanLostNotebook.PartI.Ch721Kernel

variable {k : ℕ} {χ : ℕ → ℝ}

/-- `1 - a * b^j > 0` for `0 < a < 1`, `0 < b < 1`. -/
lemma ch07_factor_pos (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) (j : ℕ) :
    0 < 1 - a * b ^ j := by
  have hle : a * b ^ j ≤ a * 1 :=
    mul_le_mul_of_nonneg_left (pow_le_one₀ hb.le hb1.le) ha.le
  linarith

/-- The `q`-product `(a;b)_∞` converges and its log is a convergent series. -/
lemma ch07_hasProd_log (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    Summable (fun j : ℕ => Real.log (1 - a * b ^ j)) ∧
    HasProd (fun j : ℕ => (1 : ℂ) - (a : ℂ) * (b : ℂ) ^ j)
      ((Real.exp (∑' j : ℕ, Real.log (1 - a * b ^ j)) : ℝ) : ℂ) := by
  have hgeom : Summable (fun j : ℕ => a * b ^ j) :=
    (summable_geometric_of_lt_one hb.le hb1).mul_left a
  have hlog : Summable (fun j : ℕ => Real.log (1 - a * b ^ j)) := by
    simpa only [sub_eq_add_neg] using
      Real.summable_log_one_add_of_summable hgeom.neg
  have hr : HasProd (fun j : ℕ => 1 - a * b ^ j)
      (Real.exp (∑' j : ℕ, Real.log (1 - a * b ^ j))) :=
    Real.hasProd_of_hasSum_log (ch07_factor_pos a b ha ha1 hb hb1) hlog.hasSum
  refine ⟨hlog, ?_⟩
  refine (hr.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun ?_
  intro j
  change (1 : ℂ) - (a : ℂ) * (b : ℂ) ^ j =
    ((1 - a * b ^ j : ℝ) : ℂ)
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow]

/-- Real part of the infinite `q`-product. -/
lemma ch07_poch_real (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    (qPochInf (a : ℂ) (b : ℂ)).re =
      Real.exp (∑' j : ℕ, Real.log (1 - a * b ^ j)) := by
  unfold qPochInf
  rw [(ch07_hasProd_log a b ha ha1 hb hb1).2.tprod_eq, Complex.ofReal_re]

/-- Fubini for the log series. -/
lemma ch07_log_poch_lambert (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    Summable (fun m : ℕ => a ^ (m + 1) / ((m : ℝ) + 1) /
      (1 - b ^ (m + 1))) ∧
    -Real.log (qPochInf (a : ℂ) (b : ℂ)).re =
      ∑' m : ℕ, a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1)) := by
  let f : ℕ → ℕ → ℝ := fun j m =>
    (a * b ^ j) ^ (m + 1) / ((m : ℝ) + 1)
  have hrow (j : ℕ) : HasSum (f j) (-Real.log (1 - a * b ^ j)) := by
    have hp : 0 < a * b ^ j := mul_pos ha (pow_pos hb j)
    have hlt : a * b ^ j < 1 := by
      linarith only [ch07_factor_pos a b ha ha1 hb hb1 j]
    have habs : |a * b ^ j| < 1 := by rw [abs_of_pos hp]; exact hlt
    simpa only [f] using Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hf0 : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry f p := by
    rintro ⟨j,m⟩
    dsimp [Function.uncurry,f]
    positivity
  have hf : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg hf0).2
    refine ⟨fun j => (hrow j).summable, ?_⟩
    have hlog := (ch07_hasProd_log a b ha ha1 hb hb1).1.neg
    exact hlog.congr (fun j => (hrow j).tsum_eq.symm)
  have hcol (m : ℕ) : HasSum (fun j => f j m)
      (a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) := by
    have hbpow : b ^ (m + 1) < 1 :=
      pow_lt_one₀ hb.le hb1 (by omega : m + 1 ≠ 0)
    have hgeom := (hasSum_geometric_of_lt_one (pow_nonneg hb.le (m + 1))
      hbpow).mul_left (a ^ (m + 1) / ((m : ℝ) + 1))
    have hs : HasSum
        (fun j : ℕ => (a ^ (m + 1) / ((m : ℝ) + 1)) * (b ^ (m + 1)) ^ j)
        (a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) := by
      simpa only [div_eq_mul_inv] using hgeom
    refine hs.congr_fun ?_
    intro j
    dsimp [f]
    have he : (b ^ j) ^ (m + 1) = (b ^ (m + 1)) ^ j := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm j (m + 1)]
    rw [mul_pow, he]
    ring
  have hf' : Summable (fun p : ℕ × ℕ => f p.2 p.1) := hf.prod_symm
  have hcols : Summable (fun m : ℕ =>
      a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) :=
    (hf'.hasSum.prod_fiberwise hcol).summable
  refine ⟨hcols, ?_⟩
  calc
    -Real.log (qPochInf (a : ℂ) (b : ℂ)).re =
        -(∑' j : ℕ, Real.log (1 - a * b ^ j)) := by
      rw [ch07_poch_real a b ha ha1 hb hb1, Real.log_exp]
    _ = ∑' j : ℕ, -Real.log (1 - a * b ^ j) := by rw [tsum_neg]
    _ = ∑' j : ℕ, ∑' m : ℕ, f j m :=
      tsum_congr (fun j => (hrow j).tsum_eq.symm)
    _ = ∑' m : ℕ, ∑' j : ℕ, f j m := hf.tsum_comm.symm
    _ = _ := tsum_congr (fun m => (hcol m).tsum_eq)

/-- Positivity of `ch07Poch k r x`. -/
lemma ch07Poch_pos [NeZero k] (hk : 3 ≤ k) (x : ℝ) (hx : 0 < x) (r : ℕ)
    (hr : r ∈ Finset.Icc 1 (k - 1)) : 0 < ch07Poch k r x := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
  have ha : 0 < Real.exp (-(r : ℝ) * x) := Real.exp_pos _
  have ha1 : Real.exp (-(r : ℝ) * x) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hb : 0 < Real.exp (-(k : ℝ) * x) := Real.exp_pos _
  have hb1 : Real.exp (-(k : ℝ) * x) < 1 := Real.exp_lt_one_iff.mpr (by
    have hkR : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    nlinarith)
  unfold ch07Poch
  rw [ch07_poch_real _ _ ha ha1 hb hb1]
  exact Real.exp_pos _

/-- The Lambert-series identity for the character product. -/
lemma ch07_log_lambert [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (x : ℝ) (hx : 0 < x) :
    Summable (fun m : ℕ => ch07Kernel k χ (((m : ℝ) + 1) * x) / ((m : ℝ) + 1)) ∧
    Real.log (ch07Product k χ x) =
      ∑' m : ℕ, ch07Kernel k χ (((m : ℝ) + 1) * x) / ((m : ℝ) + 1) := by
  let a : ℕ → ℝ := fun r => Real.exp (-(r : ℝ) * x)
  let b : ℝ := Real.exp (-(k : ℝ) * x)
  have hb : 0 < b := Real.exp_pos _
  have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by
    have hkR : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    nlinarith)
  have ha (r : ℕ) : 0 < a r := Real.exp_pos _
  have ha1 (r : ℕ) (hr : r ∈ Finset.Icc 1 (k - 1)) : a r < 1 := by
    have hr0 : (0:ℝ) < r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hL (r : ℕ) (hr : r ∈ Finset.Icc 1 (k - 1)) :
      Summable (fun m : ℕ => a r ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) :=
    (ch07_log_poch_lambert (a r) b (ha r) (ha1 r hr) hb hb1).1
  have hlog (r : ℕ) (hr : r ∈ Finset.Icc 1 (k - 1)) :
      Real.log (ch07Poch k r x) =
        -∑' m : ℕ, a r ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1)) := by
    have hp := ch07_poch_real (a r) b (ha r) (ha1 r hr) hb hb1
    have h2 := (ch07_log_poch_lambert (a r) b (ha r) (ha1 r hr) hb hb1).2
    unfold ch07Poch
    rw [hp, Real.log_exp]
    rw [← h2]
    simp only [neg_neg]
    rw [hp, Real.log_exp]
  have hprod : Real.log (ch07Product k χ x) =
      ∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * (∑' m : ℕ, a r ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) := by
    unfold ch07Product
    rw [Real.log_prod (f := fun r => (ch07Poch k r x).rpow (-χ r))
      (fun r hr => (Real.rpow_pos_of_pos (ch07Poch_pos hk x hx r hr) _).ne')]
    apply Finset.sum_congr rfl
    intro r hr
    have hlr : Real.log ((ch07Poch k r x).rpow (-χ r)) =
        (-χ r) * Real.log (ch07Poch k r x) :=
      Real.log_rpow (ch07Poch_pos hk x hx r hr) (-χ r)
    rw [hlr, hlog r hr]
    ring
  have hswap : (∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * (∑' m : ℕ, a r ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))))
      = ∑' m : ℕ, ∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * (a r ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) := by
    have h : HasSum
        (fun m : ℕ => ∑ r ∈ Finset.Icc 1 (k - 1),
          χ r * (a r ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))))
        (∑ r ∈ Finset.Icc 1 (k - 1),
          χ r * (∑' m : ℕ, a r ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1)))) := by
      apply hasSum_sum
      intro r hr
      exact (hL r hr).hasSum.mul_left (χ r)
    exact h.tsum_eq.symm
  have hker (m : ℕ) : (∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * (a r ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))))
      = ch07Kernel k χ (((m : ℝ) + 1) * x) / ((m : ℝ) + 1) := by
    have ht : ((m : ℝ) + 1) * x ≠ 0 := by
      have h1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
      exact mul_ne_zero (ne_of_gt h1) (ne_of_gt hx)
    rw [ch07Kernel_eq_finite hk hprim (((m : ℝ) + 1) * x) ht, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    have h1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
    have hbne : 1 - b ^ (m + 1) ≠ 0 := by
      have hbpow : b ^ (m + 1) < 1 := pow_lt_one₀ hb.le hb1 (by omega : m + 1 ≠ 0)
      linarith
    have ha_eq : a r ^ (m + 1) = Real.exp (-(r : ℝ) * (((m : ℝ) + 1) * x)) := by
      dsimp [a]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hb_eq : b ^ (m + 1) = Real.exp (-(k : ℝ) * (((m : ℝ) + 1) * x)) := by
      dsimp [b]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [ha_eq, hb_eq]
    field_simp [h1.ne', hbne]
  refine ⟨?_, ?_⟩
  · have hs : Summable (fun m : ℕ => ∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * (a r ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1)))) :=
      (hasSum_sum (s := Finset.Icc 1 (k - 1))
        (fun r hr => (hL r hr).hasSum.mul_left (χ r))).summable
    exact hs.congr (fun m => hker m)
  · rw [hprod, hswap]
    exact tsum_congr hker

/-- The logarithm of an infinite `q`-product. -/
def ch07LogP (a b : ℝ) : ℝ :=
  Real.log (qPochInf (a : ℂ) (b : ℂ)).re

/-- `ch07LogP a b` as the sum of the logarithms of its factors. -/
lemma ch07LogP_eq (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    ch07LogP a b = ∑' j : ℕ, Real.log (1 - a * b ^ j) := by
  unfold ch07LogP
  rw [ch07_poch_real a b ha ha1 hb hb1, Real.log_exp]

/-- Splitting the `q`-product logarithm after `M` factors. -/
lemma ch07LogP_split (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) (M : ℕ) :
    ch07LogP a b =
      (∑ j ∈ Finset.range M, Real.log (1 - a * b ^ j)) + ch07LogP (a * b ^ M) b := by
  have haM : 0 < a * b ^ M := mul_pos ha (pow_pos hb M)
  have haM1 : a * b ^ M < 1 :=
    (mul_le_of_le_one_right ha.le (pow_le_one₀ hb.le hb1.le)).trans_lt ha1
  rw [ch07LogP_eq a b ha ha1 hb hb1, ch07LogP_eq _ b haM haM1 hb hb1]
  have h := (ch07_hasProd_log a b ha ha1 hb hb1).1.sum_add_tsum_nat_add M
  have he : (∑' j : ℕ, Real.log (1 - a * b ^ (j + M))) =
      ∑' j : ℕ, Real.log (1 - (a * b ^ M) * b ^ j) := by
    apply tsum_congr
    intro j
    rw [pow_add]
    congr 1 <;> ring
  rw [he] at h
  exact h.symm

/-- The finite prefix of the product logarithm. -/
def ch07Prefix (k : ℕ) (χ : ℕ → ℝ) (x : ℝ) (M : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (k - 1), χ r * ∑ j ∈ Finset.range M,
    (-Real.log (1 - Real.exp (-((r : ℝ) + (k : ℝ) * (j : ℝ)) * x)))

/-- L18: splitting the product logarithm into a finite prefix and a shifted
Lambert series. -/
lemma ch07_log_product_split [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (x : ℝ) (hx : 0 < x) (M : ℕ) :
    Real.log (ch07Product k χ x) =
      ch07Prefix k χ x M +
        ∑' m : ℕ, (Real.exp (-((k : ℝ) * x)) ^ M) ^ (m + 1) *
          ch07Kernel k χ (((m : ℝ) + 1) * x) / ((m : ℝ) + 1) := by
  let a : ℕ → ℝ := fun r => Real.exp (-(r : ℝ) * x)
  let b : ℝ := Real.exp (-(k : ℝ) * x)
  let w : ℝ := b ^ M
  have hb : 0 < b := Real.exp_pos _
  have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by
    have hkR : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    nlinarith)
  have ha (r : ℕ) : 0 < a r := Real.exp_pos _
  have ha1 (r : ℕ) (hr : r ∈ Finset.Icc 1 (k - 1)) : a r < 1 := by
    have hr0 : (0:ℝ) < r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hw : 0 < w := pow_pos hb M
  -- Step 1: log P = sum of per-residue log products.
  have hprod : Real.log (ch07Product k χ x) =
      ∑ r ∈ Finset.Icc 1 (k - 1), χ r * (-ch07LogP (a r) b) := by
    unfold ch07Product
    rw [Real.log_prod (f := fun r => (ch07Poch k r x).rpow (-χ r))
      (fun r hr => (Real.rpow_pos_of_pos (ch07Poch_pos hk x hx r hr) _).ne')]
    apply Finset.sum_congr rfl
    intro r hr
    have hP : ch07LogP (a r) b = Real.log (ch07Poch k r x) := rfl
    have hlr : Real.log ((ch07Poch k r x).rpow (-χ r)) =
        (-χ r) * Real.log (ch07Poch k r x) :=
      Real.log_rpow (ch07Poch_pos hk x hx r hr) (-χ r)
    rw [hlr, hP]
    ring
  -- Step 2: split each residue.
  have hsplit : ∀ r ∈ Finset.Icc 1 (k - 1),
      ch07LogP (a r) b =
        (∑ j ∈ Finset.range M,
          Real.log (1 - Real.exp (-((r : ℝ) + (k : ℝ) * (j : ℝ)) * x))) +
        ch07LogP (Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) b := by
    intro r hr
    have h := ch07LogP_split (a r) b (ha r) (ha1 r hr) hb hb1 M
    rw [h]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have he : a r * b ^ j = Real.exp (-((r : ℝ) + (k : ℝ) * (j : ℝ)) * x) := by
        dsimp [a, b]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [he]
    · congr 1
      dsimp [a, b]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
  -- Step 3: the shifted log products are Lambert series.
  have htail (r : ℕ) (hr : r ∈ Finset.Icc 1 (k - 1)) :
      -ch07LogP (Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) b =
        ∑' m : ℕ, (Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) ^ (m + 1) /
          ((m : ℝ) + 1) / (1 - b ^ (m + 1)) := by
    have ha' : 0 < Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x) := Real.exp_pos _
    have ha1' : Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      have hr0 : (0:ℝ) < r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      have hM : (0:ℝ) ≤ M := by positivity
      have hkR : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hpos : (0:ℝ) < (r:ℝ) + (k:ℝ) * (M:ℝ) := by positivity
      nlinarith [mul_pos hpos hx]
    have h := (ch07_log_poch_lambert (Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) b
      ha' ha1' hb hb1).2
    unfold ch07LogP at h ⊢
    exact h
  have htail_sum : (∑ r ∈ Finset.Icc 1 (k - 1),
        χ r * (-ch07LogP (Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) b))
      = ∑' m : ℕ, w ^ (m + 1) * ch07Kernel k χ (((m : ℝ) + 1) * x) / ((m : ℝ) + 1) := by
    have hrew : (∑ r ∈ Finset.Icc 1 (k - 1),
          χ r * (-ch07LogP (Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) b))
        = ∑ r ∈ Finset.Icc 1 (k - 1), χ r * (∑' m : ℕ,
            (Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) ^ (m + 1) /
              ((m : ℝ) + 1) / (1 - b ^ (m + 1))) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [htail r hr]
    rw [hrew]
    have hsum_eq : (∑ r ∈ Finset.Icc 1 (k - 1), χ r * (∑' m : ℕ,
          (Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) ^ (m + 1) /
            ((m : ℝ) + 1) / (1 - b ^ (m + 1))))
        = ∑' m : ℕ, ∑ r ∈ Finset.Icc 1 (k - 1), χ r *
          ((Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) ^ (m + 1) /
            ((m : ℝ) + 1) / (1 - b ^ (m + 1))) := by
      have h : HasSum (fun m : ℕ => ∑ r ∈ Finset.Icc 1 (k - 1), χ r *
            ((Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) ^ (m + 1) /
              ((m : ℝ) + 1) / (1 - b ^ (m + 1))))
          (∑ r ∈ Finset.Icc 1 (k - 1), χ r * (∑' m : ℕ,
            (Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) ^ (m + 1) /
              ((m : ℝ) + 1) / (1 - b ^ (m + 1)))) := by
        apply hasSum_sum
        intro r hr
        have ha' : 0 < Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x) := Real.exp_pos _
        have ha1' : Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x) < 1 := by
          apply Real.exp_lt_one_iff.mpr
          have hr0 : (0:ℝ) < r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
          have hM : (0:ℝ) ≤ M := by positivity
          have hkR : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          have hpos : (0:ℝ) < (r:ℝ) + (k:ℝ) * (M:ℝ) := by positivity
          nlinarith [mul_pos hpos hx]
        exact ((ch07_log_poch_lambert _ b ha' ha1' hb hb1).1).hasSum.mul_left (χ r)
      exact h.tsum_eq.symm
    rw [hsum_eq]
    apply tsum_congr
    intro m
    have ht : ((m : ℝ) + 1) * x ≠ 0 := by
      have h1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
      exact mul_ne_zero (ne_of_gt h1) (ne_of_gt hx)
    have hb_eq : b ^ (m + 1) = Real.exp (-(k : ℝ) * (((m : ℝ) + 1) * x)) := by
      dsimp [b]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hker := ch07Kernel_eq_finite hk hprim (((m : ℝ) + 1) * x) ht
    have h1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
    have hbne : 1 - b ^ (m + 1) ≠ 0 := by
      have hbpow : b ^ (m + 1) < 1 := pow_lt_one₀ hb.le hb1 (by omega : m + 1 ≠ 0)
      linarith
    rw [hker, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have harith : (Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) ^ (m + 1) =
        w ^ (m + 1) * Real.exp (-(r : ℝ) * (((m : ℝ) + 1) * x)) := by
      dsimp [w, b]
      conv_rhs => rw [← pow_mul, ← Real.exp_nat_mul]
      conv_lhs => rw [← Real.exp_nat_mul]
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [harith, hb_eq]
    field_simp [h1.ne', hbne]
  -- assemble
  calc
    Real.log (ch07Product k χ x)
        = ∑ r ∈ Finset.Icc 1 (k - 1), χ r * (-ch07LogP (a r) b) := hprod
    _ = ∑ r ∈ Finset.Icc 1 (k - 1), χ r *
        (-(∑ j ∈ Finset.range M,
          Real.log (1 - Real.exp (-((r : ℝ) + (k : ℝ) * (j : ℝ)) * x))) -
        ch07LogP (Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) b) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hsplit r hr]
      ring
    _ = ch07Prefix k χ x M +
        ∑ r ∈ Finset.Icc 1 (k - 1),
          χ r * (-ch07LogP (Real.exp (-((r : ℝ) + (k : ℝ) * (M : ℝ)) * x)) b) := by
      unfold ch07Prefix
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hA : (∑ j ∈ Finset.range M,
            (-Real.log (1 - Real.exp (-((r : ℝ) + (k : ℝ) * (j : ℝ)) * x))))
          = - (∑ j ∈ Finset.range M,
            Real.log (1 - Real.exp (-((r : ℝ) + (k : ℝ) * (j : ℝ)) * x))) := by
        rw [Finset.sum_neg_distrib]
      rw [hA, ← mul_add]
      ring
    _ = _ := by
      rw [htail_sum]
      simp only [w, b, neg_mul]
lemma ch07_oddG_lambert [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (x : ℝ) (hx : 0 < x) :
    ch07OddG k χ x =
      (∑' m : ℕ, ch07Kernel k χ (((m : ℝ) + 1) * x) / ((m : ℝ) + 1)) -
        ch07Moment k χ 1 / (k : ℝ) * Real.log ((k : ℝ) * x) -
        ∑ r ∈ Finset.Icc 1 (k - 1), χ r * Real.log (Real.Gamma ((r : ℝ) / (k : ℝ))) := by
  unfold ch07OddG
  rw [(ch07_log_lambert hk hprim x hx).2]

/-- The kernel is differentiable with derivative its first jet. -/
lemma ch07Kernel_hasDerivAt (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (ch07Kernel k χ) (iteratedDeriv 1 (ch07Kernel k χ) t) t := by
  have hd : Differentiable ℝ (ch07Kernel k χ) :=
    (ch07Kernel_smooth (χ := χ) k hk).differentiable (by simp)
  have h := (hd.differentiableAt (x := t)).hasDerivAt
  rw [iteratedDeriv_one]
  exact h

/-- Termwise differentiation of the Lambert series. -/
lemma ch07_log_hasDerivAt [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log (ch07Product k χ y))
      (∑' m : ℕ, iteratedDeriv 1 (ch07Kernel k χ) (((m : ℝ) + 1) * x)) x := by
  obtain ⟨C, hC0, hC⟩ := ch07Kernel_jet_bound (χ := χ) k (by omega : 1 ≤ k) 1
  let u : ℕ → ℝ := fun m => C * Real.exp (-(x / 2)) ^ (m + 1)
  have hu : Summable u :=
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith)))).mul_left C
  have hd (m : ℕ) (y : ℝ) :
      HasDerivAt (fun z : ℝ => ch07Kernel k χ (((m : ℝ) + 1) * z) / ((m : ℝ) + 1))
        (iteratedDeriv 1 (ch07Kernel k χ) (((m : ℝ) + 1) * y)) y := by
    have hm : HasDerivAt (fun z : ℝ => ((m : ℝ) + 1) * z) ((m : ℝ) + 1) y := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul ((m : ℝ) + 1)
    have h := ((ch07Kernel_hasDerivAt (χ := χ) k (by omega : 1 ≤ k) _).comp y hm).div_const ((m : ℝ) + 1)
    convert h using 1 <;> try rfl
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity] <;> ring
  have hb (m : ℕ) (y : ℝ) (hy : y ∈ Set.Ioi (x / 2)) :
      ‖iteratedDeriv 1 (ch07Kernel k χ) (((m : ℝ) + 1) * y)‖ ≤ u m := by
    have hy' : x / 2 < y := hy
    have hy0 : 0 < y := by linarith
    have hm : 0 < (m : ℝ) + 1 := by positivity
    calc
      _ ≤ C * Real.exp (-(((m : ℝ) + 1) * y)) := hC _ (mul_nonneg hm.le hy0.le)
      _ ≤ C * Real.exp (-(((m : ℝ) + 1) * (x / 2))) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hy'.le hm.le))
      _ = u m := by
        dsimp [u]
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  have hx' : x ∈ Set.Ioi (x / 2) := by change x / 2 < x; linarith
  have h : HasDerivAt
      (fun y : ℝ => ∑' m : ℕ, ch07Kernel k χ (((m : ℝ) + 1) * y) / ((m : ℝ) + 1))
      (∑' m : ℕ, iteratedDeriv 1 (ch07Kernel k χ) (((m : ℝ) + 1) * x)) x :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi (x / 2)).isPreconnected
      (fun m y _ => hd m y) hb hx' (ch07_log_lambert hk hprim x hx).1 hx'
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (ch07_log_lambert hk hprim y (show 0 < y from hy)).2

/-- L17: derivative of the normalized logarithm on the positive half-line. -/
lemma ch07_oddG_hasDerivAt [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (x : ℝ) (hx : 0 < x) :
    HasDerivAt (ch07OddG k χ)
      ((∑' m : ℕ, iteratedDeriv 1 (ch07Kernel k χ) (((m : ℝ) + 1) * x)) -
        ch07Moment k χ 1 / ((k : ℝ) * x)) x := by
  have hm : HasDerivAt (fun y : ℝ => (k : ℝ) * y) (k : ℝ) x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul (k : ℝ)
  have hlog : HasDerivAt (fun y : ℝ => Real.log ((k : ℝ) * y)) (1 / x) x := by
    have h := (Real.hasDerivAt_log (show (k : ℝ) * x ≠ 0 by positivity)).comp x hm
    convert h using 1 <;> try rfl
    field_simp [show (k : ℝ) ≠ 0 by positivity, hx.ne'] <;> ring
  have hn : HasDerivAt (fun y : ℝ => ch07Moment k χ 1 / (k : ℝ) * Real.log ((k : ℝ) * y))
      (ch07Moment k χ 1 / ((k : ℝ) * x)) x := by
    have h := hlog.const_mul (ch07Moment k χ 1 / (k : ℝ))
    convert h using 1 <;> try rfl
    field_simp [show (k : ℝ) ≠ 0 by positivity, hx.ne'] <;> ring
  have h := ((ch07_log_hasDerivAt hk hprim x hx).sub hn).sub_const
    (∑ r ∈ Finset.Icc 1 (k - 1), χ r * Real.log (Real.Gamma ((r : ℝ) / (k : ℝ))))
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp only [Pi.sub_apply, ch07_oddG_lambert hk hprim y hy,
    (ch07_log_lambert hk hprim y hy).2]

end Ch721Lambert
end RamanujanLostNotebook.PartI
end


