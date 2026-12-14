-- Prove2me | Definitions.hex_99.hex_ac.Def_RNotes_P2M_PartI_ch6_rr_real_zero
-- name    : RNotes_P2M_PartI_ch6_rr_real_zero
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:32:54.442895+00:00
-- url     : https://prove2.me/theorems/99ac964d-0482-5c48-bb54-766834299f31
-- title:
--   Lost Notebook formalization support module P2M.PartI.ch6_rr_real_zero
-- statement:
--   Support module `RNotes.P2M.PartI.ch6_rr_real_zero` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.ch6_rr_real_zero of the rnote repository at d8d674d3.

import Definitions.hex_90.hex_32.Def_RamanujanLostNotebook_PartI_ch06_ch6RRNum
import Definitions.hex_34.hex_a8.Def_RamanujanLostNotebook_PartI_ch06_ch6RRDen
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_4d.hex_d9.Def_RamanujanLostNotebook_PartI_ch06_ch6LeastZero
import Definitions.hex_0e.hex_6b.Def_RamanujanLostNotebook_PartI_ch06_ch6Zero
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_31.hex_30.Def_RNotes_P2M_PartI_entry_6_3_1_ii
import Definitions.hex_a6.hex_03.Def_RNotes_PartII_Chapter01_Entry_1_6_1
import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Real-form ingredients for the zero of `F(a,q)` (Chapter 6, Entries 6.6.1 and 6.6.3).

Shared module: real versions of `ch6RRNum` / `ch6RRDen`, the `ch6G` identification, the
continued-fraction clause, the summability conjuncts, the alternating-series bounds, the
least-zero bracket lemma, and continuity of `rrNumR`.
-/
namespace RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter Topology
open scoped BigOperators Topology

noncomputable section

/-- The real numerator series of `F(a,q)`. -/
noncomputable def rrNumR (a x : ℝ) : ℝ :=
  ∑' n : ℕ, (-a)^n * x^(n^2) / ∏ k ∈ Finset.range n, (1 - x * x^k)

/-- The real denominator series of `F(a,q)`. -/
noncomputable def rrDenR (a x : ℝ) : ℝ :=
  ∑' n : ℕ, (-a)^n * x^(n*(n+1)) / ∏ k ∈ Finset.range n, (1 - x * x^k)

/-- `qPoch` agrees with the recursive finite q-Pochhammer symbol. -/
theorem qPoch_eq_finite (a q : ℂ) (n : ℕ) :
    qPoch a q n = Upstream.finiteQPoch a q n := by
  unfold qPoch
  exact (finiteQPoch_eq_prod_range a q n).symm

/-- `ch6RRNum` is the complexification of `rrNumR`. -/
theorem ch6RRNum_eq_rrNumR (a x : ℝ) : ch6RRNum a x = (rrNumR a x : ℂ) := by
  unfold ch6RRNum rrNumR qPoch
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  push_cast
  rfl

/-- `ch6RRDen` is the complexification of `rrDenR`. -/
theorem ch6RRDen_eq_rrDenR (a x : ℝ) : ch6RRDen a x = (rrDenR a x : ℂ) := by
  unfold ch6RRDen rrDenR qPoch
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  push_cast
  rfl

/-- The `a = 0` term of `ch6G`, in product form. -/
theorem ch6G_zero_zero (l x : ℂ) (n : ℕ) :
    ch6Term 0 0 l x n = l^n * x^(n^2) / qPoch x x n := by
  rw [ch6Term_zero]
  unfold qPoch
  simp

/-- `ch6RRNum` is `ch6G 0 0 (-a) x`. -/
theorem ch6RRNum_eq_ch6G (a x : ℝ) :
    ch6RRNum a x = ch6G 0 0 (-(a:ℂ)) (x:ℂ) := by
  rw [ch6RRNum_eq_rrNumR]
  unfold ch6G rrNumR
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [ch6G_zero_zero]
  push_cast
  rfl

/-- `ch6RRDen` is `ch6G 0 0 (-a x) x`. -/
theorem ch6RRDen_eq_ch6G (a x : ℝ) :
    ch6RRDen a x = ch6G 0 0 (-(a:ℂ) * (x:ℂ)) (x:ℂ) := by
  rw [ch6RRDen_eq_rrDenR]
  unfold ch6G rrDenR
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [ch6G_zero_zero]
  unfold qPoch
  push_cast
  rw [mul_pow]
  congr 1
  rw [mul_assoc, ← pow_add, show n + n^2 = n*(n+1) by ring]

/-- If `Num(a,r) = 0` and `Den(a,r) ≠ 0` with `0 < r < 1`, then the finite continued
fractions tend to `0` (with eventual nonzero denominators). -/
theorem ch6HasCF_of_zero (a r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hnum : ch6RRNum a r = 0) (hden : ch6RRDen a r ≠ 0) :
    ch6HasCF false 1 (fun n => -(a:ℂ) * (r:ℂ)^n) (fun _ => 1) 0 := by
  have hq : ‖(r:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hb : ∀ k : ℕ, 1 + (0:ℂ) * (r:ℂ)^(k+1) ≠ 0 := by
    intro k; simp
  obtain ⟨W, hW, _hsum, hnumlim, hdenlim⟩ :=
    ch6_continuants_tendsto (0:ℂ) (-(a:ℂ)) (r:ℂ) hq hb
  have hd : (fun n : ℕ => if n = 0 then 1 else 1 + (0:ℂ)*(r:ℂ)^n) = (fun _ => 1) := by
    funext n; simp
  have hnumlim' : Tendsto
      (fun n => (ch6Continuants (fun n => -(a:ℂ)*(r:ℂ)^n) (fun _ => 1) n).1.2)
      atTop (𝓝 0) := by
    have h := hnumlim
    rw [hd] at h
    have hval : ch6G 0 0 (-(a:ℂ)) (r:ℂ) = 0 := by
      rw [← ch6RRNum_eq_ch6G]; exact hnum
    rw [hval, mul_zero] at h
    exact h
  have hdenlim' : Tendsto
      (fun n => (ch6Continuants (fun n => -(a:ℂ)*(r:ℂ)^n) (fun _ => 1) n).2.2)
      atTop (𝓝 (W * ch6RRDen a r)) := by
    have h := hdenlim
    rw [hd] at h
    have hval : ch6G 0 0 (-(a:ℂ) * (r:ℂ)) (r:ℂ) = ch6RRDen a r := by
      rw [← ch6RRDen_eq_ch6G]
    rw [hval] at h
    exact h
  have hWden : W * ch6RRDen a r ≠ 0 := mul_ne_zero hW hden
  unfold ch6HasCF
  simp only [Bool.false_eq_true, if_false, one_mul]
  constructor
  · exact hdenlim'.eventually_ne hWden
  · change Tendsto (fun n : ℕ =>
      (ch6Continuants (fun n => -(a:ℂ)*(r:ℂ)^n) (fun _ => 1) n).1.2 /
        (ch6Continuants (fun n => -(a:ℂ)*(r:ℂ)^n) (fun _ => 1) n).2.2) atTop (𝓝 0)
    have h := hnumlim'.div hdenlim' hWden
    rw [zero_div] at h
    refine Tendsto.congr ?_ h
    intro n
    simp only [Pi.div_apply]

/-- Summability of the numerator series of `ch6LeastZero`. -/
theorem ch6_summable_num (a r : ℝ) (hq : ‖(r:ℂ)‖ < 1) :
    Summable (fun n : ℕ => (-(a:ℂ))^n * (r:ℂ)^(n^2) / qPoch (r:ℂ) (r:ℂ) n) := by
  have h := Entry_1_6_1.squareTerm_summable (-(a:ℂ)) (r:ℂ) hq
  refine h.congr (fun n => ?_)
  rw [Entry_1_6_1.squareTerm, qPoch_eq_finite]

/-- Summability of the denominator series of `ch6LeastZero`. -/
theorem ch6_summable_den (a r : ℝ) (hq : ‖(r:ℂ)‖ < 1) :
    Summable (fun n : ℕ => (-(a:ℂ))^n * (r:ℂ)^(n*(n+1)) / qPoch (r:ℂ) (r:ℂ) n) := by
  have h := Entry_1_6_1.squareTerm_summable (-(a:ℂ) * (r:ℂ)) (r:ℂ) hq
  refine h.congr (fun n => ?_)
  rw [Entry_1_6_1.squareTerm, qPoch_eq_finite, mul_pow]
  congr 1
  rw [mul_assoc, ← pow_add, show n + n^2 = n*(n+1) by ring]

/-- The `n`-th numerator term of `rrNumR` (as a positive real number). -/
noncomputable def tR (a x : ℝ) (n : ℕ) : ℝ :=
  a^n * x^(n^2) / ∏ k ∈ Finset.range n, (1 - x * x^k)

/-- The `n`-th denominator term of `rrDenR` (as a positive real number). -/
noncomputable def sR (a x : ℝ) (n : ℕ) : ℝ :=
  a^n * x^(n*(n+1)) / ∏ k ∈ Finset.range n, (1 - x * x^k)

/-- `rrNumR` is the alternating series with positive terms `tR`. -/
theorem ch6_rrNumR_eq_tsum_tR (a x : ℝ) :
    rrNumR a x = ∑' n : ℕ, (-1:ℝ)^n * tR a x n := by
  unfold rrNumR tR
  apply tsum_congr
  intro n
  rw [show (-a)^n = (-1:ℝ)^n * a^n by
    rw [show -a = (-1:ℝ) * a by ring, mul_pow]]
  ring

/-- `rrDenR` is the alternating series with positive terms `sR`. -/
theorem ch6_rrDenR_eq_tsum_sR (a x : ℝ) :
    rrDenR a x = ∑' n : ℕ, (-1:ℝ)^n * sR a x n := by
  unfold rrDenR sR
  apply tsum_congr
  intro n
  rw [show (-a)^n = (-1:ℝ)^n * a^n by
    rw [show -a = (-1:ℝ) * a by ring, mul_pow]]
  ring

/-- Alternating-series bounds for a positive series with `f 0 = 1`, antitone from `n = 1`.
The limit of the shifted alternating series is `1 - ∑' i, (-1)^i f i`. -/
theorem ch6_alternating_shift {f : ℕ → ℝ} (hf0 : f 0 = 1)
    (hanti : ∀ i : ℕ, f (i+2) ≤ f (i+1))
    (hsum : Summable f) (k : ℕ) :
    (1 - ∑ i ∈ Finset.range (2*k+1), (-1:ℝ)^i * f (i+1)) ≤ (∑' i : ℕ, (-1:ℝ)^i * f i) ∧
    (∑' i : ℕ, (-1:ℝ)^i * f i) ≤ (1 - ∑ i ∈ Finset.range (2*k), (-1:ℝ)^i * f (i+1)) := by
  have hanti' : Antitone (fun i : ℕ => f (i+1)) :=
    antitone_nat_of_succ_le (fun n => by simpa [Nat.add_assoc] using hanti n)
  have hsum_shift : Summable (fun i : ℕ => f (i+1)) := (summable_nat_add_iff 1).2 hsum
  have hlim : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (-1:ℝ)^i * f (i+1)) atTop
      (𝓝 (∑' i : ℕ, (-1:ℝ)^i * f (i+1))) :=
    hsum_shift.tendsto_alternating_series_tsum
  have hshift : (∑' i : ℕ, (-1:ℝ)^i * f (i+1)) = 1 - ∑' i : ℕ, (-1:ℝ)^i * f i := by
    have h1 := hsum.alternating.tsum_eq_zero_add
    have h2 : (∑' b : ℕ, ((-1:ℝ)^(b+1) * f (b+1))) = - ∑' b : ℕ, ((-1:ℝ)^b * f (b+1)) := by
      rw [← tsum_neg]
      apply tsum_congr
      intro b
      rw [show (-1:ℝ)^(b+1) = -((-1:ℝ)^b) by rw [pow_succ]; ring]
      ring
    rw [h1, h2, hf0]
    simp only [pow_zero, one_mul]
    ring
  constructor
  · have hup := hanti'.tendsto_le_alternating_series hlim k
    rw [hshift] at hup
    linarith
  · have hlow := hanti'.alternating_series_le_tendsto hlim k
    rw [hshift] at hlow
    linarith

/-- Alternating bounds for `rrNumR` (numerator series). -/
theorem ch6_rr_alternating_num (a x : ℝ)
    (hanti : ∀ i : ℕ, tR a x (i+2) ≤ tR a x (i+1))
    (hsum : Summable (fun n : ℕ => tR a x n)) (k : ℕ) :
    (1 - ∑ i ∈ Finset.range (2*k+1), (-1:ℝ)^i * tR a x (i+1)) ≤ rrNumR a x ∧
    rrNumR a x ≤ (1 - ∑ i ∈ Finset.range (2*k), (-1:ℝ)^i * tR a x (i+1)) := by
  have h := ch6_alternating_shift (f := fun n => tR a x n) (by simp [tR]) hanti hsum k
  simpa only [ch6_rrNumR_eq_tsum_tR] using h

/-- Alternating bound for `rrDenR` (denominator series): `rrDenR ≥ 1 - sR a x 1`. -/
theorem ch6_rr_alternating_den (a x : ℝ)
    (hanti : ∀ n : ℕ, sR a x (n+1) ≤ sR a x n)
    (hsum : Summable (fun n : ℕ => sR a x n)) :
    1 - sR a x 1 ≤ rrDenR a x := by
  have hanti' : ∀ i : ℕ, sR a x (i+2) ≤ sR a x (i+1) := fun i => hanti (i+1)
  have h := ch6_alternating_shift (f := fun n => sR a x n) (by simp [sR]) hanti' hsum 0
  have h' := h.1
  simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul] at h'
  simpa only [← ch6_rrDenR_eq_tsum_sR] using h'

/-- Least-zero packaging: if `rrNumR a` is positive on `(0, lo]`, negative at `hi`,
`rrDenR a` is nonzero on `[lo, hi]`, and `rrNumR a` is continuous on `[lo, hi]`,
then the least zero in `[lo, hi]` is a `ch6LeastZero` and equals `ch6Zero a`. -/
theorem ch6_leastZero_of_bracket (a lo hi : ℝ) (h0 : 0 < lo) (hlh : lo < hi) (h1 : hi < 1)
    (hpos : ∀ x, 0 < x → x ≤ lo → 0 < rrNumR a x) (hneg : rrNumR a hi < 0)
    (hden : ∀ x ∈ Set.Icc lo hi, rrDenR a x ≠ 0)
    (hcont : ContinuousOn (rrNumR a) (Set.Icc lo hi)) :
    ∃ r, lo < r ∧ r < hi ∧ ch6LeastZero a r ∧ ch6Zero a = r := by
  let Z : Set ℝ := Set.Icc lo hi ∩ (rrNumR a) ⁻¹' {0}
  have hZne : Z.Nonempty := by
    have hmem : (0:ℝ) ∈ Set.Icc (rrNumR a hi) (rrNumR a lo) :=
      ⟨le_of_lt hneg, le_of_lt (hpos lo h0 le_rfl)⟩
    obtain ⟨x, hxI, hxf⟩ := intermediate_value_Icc' (a := lo) (b := hi) (f := rrNumR a)
      (le_of_lt hlh) hcont hmem
    exact ⟨x, hxI, hxf⟩
  have hZclosed : IsClosed Z :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZbdd : BddBelow Z := ⟨lo, by rintro x ⟨hx, _⟩; exact hx.1⟩
  have hleast : IsLeast Z (sInf Z) := hZclosed.isLeast_csInf hZne hZbdd
  have hZmem : sInf Z ∈ Z := hleast.1
  have hZI : sInf Z ∈ Set.Icc lo hi := by simpa [Z] using hZmem.1
  have hrr : rrNumR a (sInf Z) = 0 := by simpa [Z] using hZmem.2
  have hlo_lt : lo < sInf Z := by
    refine lt_of_le_of_ne hZI.1 ?_
    intro h
    rw [← h] at hrr
    have := hpos lo h0 le_rfl
    linarith
  have hi_gt : sInf Z < hi := by
    refine lt_of_le_of_ne hZI.2 ?_
    intro h
    rw [h] at hrr
    linarith
  have h0r : 0 < sInf Z := lt_trans h0 hlo_lt
  have h1r : sInf Z < 1 := lt_trans hi_gt h1
  have hq : ‖((sInf Z : ℝ):ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0r]
    exact h1r
  have hnumC : ch6RRNum a (sInf Z) = 0 := by
    rw [ch6RRNum_eq_rrNumR]
    exact_mod_cast hrr
  have hdenC : ch6RRDen a (sInf Z) ≠ 0 := by
    rw [ch6RRDen_eq_rrDenR]
    exact_mod_cast hden (sInf Z) hZI
  have hmin : ∀ x : ℝ, 0 < x → x < sInf Z → ch6RRNum a x ≠ 0 ∨ ch6RRDen a x = 0 := by
    intro x hx0 hxr
    by_cases hxle : x ≤ lo
    · left
      have hpx : 0 < rrNumR a x := hpos x hx0 hxle
      rw [ch6RRNum_eq_rrNumR]
      exact_mod_cast ne_of_gt hpx
    · left
      intro hxzero
      have hxI : x ∈ Set.Icc lo hi :=
        ⟨le_of_lt (lt_of_not_ge hxle), le_trans (le_of_lt hxr) hZI.2⟩
      have hxZ : x ∈ Z := by
        refine ⟨hxI, ?_⟩
        rw [ch6RRNum_eq_rrNumR] at hxzero
        exact_mod_cast hxzero
      have := hleast.2 hxZ
      linarith
  have hS : sInf Z ∈ {q : ℝ | 0 < q ∧ q < 1 ∧ ch6RRNum a q = 0 ∧ ch6RRDen a q ≠ 0} :=
    ⟨h0r, h1r, hnumC, hdenC⟩
  have hbound : ∀ q ∈ {q : ℝ | 0 < q ∧ q < 1 ∧ ch6RRNum a q = 0 ∧ ch6RRDen a q ≠ 0},
      sInf Z ≤ q := by
    intro q hq'
    have hq0 : ch6RRNum a q = 0 := hq'.2.2.1
    rw [ch6RRNum_eq_rrNumR] at hq0
    have hq0R : rrNumR a q = 0 := by exact_mod_cast hq0
    by_cases hql : q < lo
    · have hpx : 0 < rrNumR a q := hpos q hq'.1 (le_of_lt hql)
      exact absurd hq0R (ne_of_gt hpx)
    · by_cases hqi : hi < q
      · linarith [hi_gt]
      · have hqI : q ∈ Set.Icc lo hi := ⟨le_of_not_gt hql, le_of_not_gt hqi⟩
        have hqZ : q ∈ Z := ⟨hqI, hq0R⟩
        exact hleast.2 hqZ
  refine ⟨sInf Z, hlo_lt, hi_gt, ?_, ?_⟩
  · refine ⟨h0r, h1r, ch6_summable_num a (sInf Z) hq, ch6_summable_den a (sInf Z) hq,
      hnumC, hdenC, ch6HasCF_of_zero a (sInf Z) h0r h1r hnumC hdenC, hmin⟩
  · unfold ch6Zero
    exact (show IsLeast {q : ℝ | 0 < q ∧ q < 1 ∧ ch6RRNum a q = 0 ∧ ch6RRDen a q ≠ 0}
      (sInf Z) from ⟨hS, hbound⟩).csInf_eq

/-- Continuity of `rrNumR a` on `[0, ρ]`, for `0 < ρ < 1` and `a ρ² < 1 - ρ`. -/
theorem continuousOn_rrNumR (a ρ : ℝ) (ha : 0 ≤ a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hratio : a * ρ^2 < 1 - ρ) :
    ContinuousOn (rrNumR a) (Set.Icc 0 ρ) := by
  have hden : 0 < 1 - ρ := by linarith
  have hr : a * ρ^2 / (1 - ρ) < 1 := (div_lt_one hden).2 hratio
  have hr0 : 0 ≤ a * ρ^2 / (1 - ρ) := div_nonneg (mul_nonneg ha (sq_nonneg ρ)) (le_of_lt hden)
  have hnorm : ‖a * ρ^2 / (1 - ρ)‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hu : Summable (fun n : ℕ => (1/ρ) * (a * ρ^2 / (1-ρ))^n) :=
    (summable_geometric_of_norm_lt_one hnorm).mul_left (1/ρ)
  have hf : ∀ n : ℕ, ContinuousOn
      (fun x : ℝ => (-a)^n * x^(n^2) / ∏ k ∈ Finset.range n, (1 - x * x^k)) (Set.Icc 0 ρ) := by
    intro n
    apply ContinuousOn.div
    · exact ContinuousOn.mul continuousOn_const (continuousOn_id.pow (n^2))
    · exact continuousOn_finsetProd _ (fun k hk => ContinuousOn.sub continuousOn_const
        (continuousOn_id.mul (continuousOn_id.pow k)))
    · intro x hx
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      have hxk : x * x^k < 1 := by
        rw [← pow_succ']
        exact lt_of_le_of_lt (pow_le_pow_left₀ hx.1 hx.2 (k+1))
          (pow_lt_one₀ (le_of_lt hρ0) hρ1 (by omega))
      linarith
  have hfu : ∀ n x, x ∈ Set.Icc 0 ρ →
      ‖(-a)^n * x^(n^2) / ∏ k ∈ Finset.range n, (1 - x * x^k)‖
        ≤ (1/ρ) * (a * ρ^2 / (1-ρ))^n := by
    intro n x hx
    have hx0 : 0 ≤ x := hx.1
    have hxρ : x ≤ ρ := hx.2
    have hxpow_lt : ∀ k : ℕ, x * x^k < 1 := by
      intro k
      rw [← pow_succ']
      exact lt_of_le_of_lt (pow_le_pow_left₀ hx0 hxρ (k+1))
        (pow_lt_one₀ (le_of_lt hρ0) hρ1 (by omega))
    have hprodpos : 0 < ∏ k ∈ Finset.range n, (1 - x * x^k) := by
      apply Finset.prod_pos
      intro k hk
      linarith [hxpow_lt k]
    have hprodge : (1-ρ)^n ≤ ∏ k ∈ Finset.range n, (1 - x * x^k) := by
      have hconst : (1-ρ)^n = ∏ _k ∈ Finset.range n, (1-ρ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hconst]
      apply Finset.prod_le_prod
      · intro k hk
        positivity
      · intro k hk
        have hxk : x * x^k ≤ ρ * ρ^k := by
          rw [← pow_succ', ← pow_succ']
          exact pow_le_pow_left₀ hx0 hxρ (k+1)
        have hρpow : ρ * ρ^k ≤ ρ := by
          rw [← pow_succ']
          simpa using pow_le_pow_of_le_one (le_of_lt hρ0) hρ1.le (by omega : 1 ≤ k+1)
        linarith
    have hnum : ‖(-a)^n * x^(n^2)‖ = a^n * x^(n^2) := by
      rw [norm_mul, norm_pow, norm_pow, norm_neg, Real.norm_eq_abs, abs_of_nonneg ha,
        Real.norm_eq_abs, abs_of_nonneg hx0]
    rw [norm_div, hnum, Real.norm_eq_abs, abs_of_pos hprodpos]
    have hstep1 : a^n * x^(n^2) / ∏ k ∈ Finset.range n, (1 - x * x^k)
        ≤ a^n * ρ^(n^2) / (1-ρ)^n := by
      gcongr
    refine le_trans hstep1 ?_
    have hstep2 : a^n * ρ^(n^2) / (1-ρ)^n ≤ (1/ρ) * (a * ρ^2 / (1-ρ))^n := by
      rcases n with _ | n
      · norm_num
        rw [← one_div, le_div_iff₀ hρ0]
        simpa using hρ1.le
      · rcases n with _ | n
        · norm_num
          rw [show ρ⁻¹ * (a * ρ^2 / (1-ρ)) = a * ρ / (1-ρ) by
                field_simp [ne_of_gt hρ0, ne_of_gt hden]]
        · have hn : 2*(n+2) ≤ (n+2)^2 := by nlinarith
          have hpow : ρ^((n+2)^2) ≤ ρ^(2*(n+2)) :=
            pow_le_pow_of_le_one (le_of_lt hρ0) (le_of_lt hρ1) hn
          have hident : a^(n+2) * ρ^(2*(n+2)) / (1-ρ)^(n+2)
              = (a * ρ^2 / (1-ρ))^(n+2) := by
            rw [div_pow, mul_pow, ← pow_mul]
          calc a^(n+2) * ρ^((n+2)^2) / (1-ρ)^(n+2)
              ≤ a^(n+2) * ρ^(2*(n+2)) / (1-ρ)^(n+2) := by gcongr
            _ = (a * ρ^2 / (1-ρ))^(n+2) := hident
            _ ≤ (1/ρ) * (a * ρ^2 / (1-ρ))^(n+2) := by
                have hle : (1:ℝ) ≤ 1/ρ := by
                  rw [le_div_iff₀ hρ0]
                  simpa using hρ1.le
                have hX : (0:ℝ) ≤ (a * ρ^2 / (1-ρ))^(n+2) := pow_nonneg hr0 _
                simpa using mul_le_mul_of_nonneg_right hle hX
    exact hstep2
  have h := continuousOn_tsum
    (f := fun n x => (-a)^n * x^(n^2) / ∏ k ∈ Finset.range n, (1 - x * x^k)) hf hu hfu
  change ContinuousOn (fun x : ℝ => ∑' n : ℕ,
    (-a)^n * x^(n^2) / ∏ k ∈ Finset.range n, (1 - x * x^k)) (Set.Icc 0 ρ)
  exact h

end
end RamanujanLostNotebook.PartI


