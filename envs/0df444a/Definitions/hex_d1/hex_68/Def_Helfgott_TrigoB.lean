-- Prove2me | Definitions.hex_d1.hex_68.Def_Helfgott_TrigoB
-- name    : Helfgott_TrigoB
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T03:45:17.712995+00:00
-- url     : https://prove2.me/theorems/d1685905-26ea-5591-a272-e8f9e07cfc03
-- title:
--   [H, Ch.4] trig sum machinery B: Approx, Lemma 4.1.1, minA, Taylor, Lemma 4.1.2, residue_form
-- statement:
--   Port of TernaryGoldbach.MinorArcs.TrigSums.lean (lines 733-1683): the `Approx` type for major arcs, [H, Lemma 4.1.1] (reduction of minA-sums over an interval to residue windows with core bounds), `minA` basics, Taylor-derivative comparison machinery, [H, Lemma 4.1.2] bounds, and `residue_form`/`residue_form_gen`.

import Mathlib
import Definitions.hex_93.hex_72.Def_Helfgott_TrigoA

/-! # [H, Ch.4] trigonometric-sum machinery (part B): Approx, Lemma 4.1.1, minA, Taylor bounds, Lemma 4.1.2, residue_form. Port of TrigSums.lean lines 733-1683. -/

open Real Set MeasureTheory

namespace TernaryGoldbach.MinorArcs
/-- `α = a/q + β/qQ`, `(a, q) = 1`, `|β| ≤ 1`, `q ≤ Q` [H, Lemmas 4.1.1–4.1.3]. -/
def Approx (α : ℝ) (a : ℤ) (q : ℕ) (Q : ℝ) : Prop :=
  1 ≤ q ∧ IsCoprime a (q : ℤ) ∧ ∃ β : ℝ, |β| ≤ 1 ∧ α = a / q + β / (q * Q) ∧ (q : ℝ) ≤ Q

theorem sin_sq_add_int_mul_pi (x : ℝ) (k : ℤ) : Real.sin (x + k * π) ^ 2 = Real.sin x ^ 2 := by
  rw [Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul, show ((2 : ℕ) : ℤ) = 2 by rfl,
    mul_comm k 2, zpow_mul]
  norm_num

/-- **Reduction to residues.**  For `n ∈ (y, y + q]`, the terms `min(A, C/sin²(παn))` are, up to
reordering, `min(A, C f_q(R + τ_R))` for `R = 0, …, q-1`, with all `τ_R` in a window
`[s - 1/2, s + 1/2]`, `0 ≤ s ≤ 1/2`. -/
theorem residue_formΦ {α Q : ℝ} {a : ℤ} {q : ℕ} (h : Approx α a q Q) (y : ℝ) (Φ : ℝ → ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 / 2 ∧ ∃ τ : ℕ → ℝ, (∀ R, τ R ∈ Icc (s - 1 / 2) (s + 1 / 2)) ∧
      ∑ n ∈ Finset.Ioc ⌊y⌋ ⌊y + q⌋, Φ (Real.sin (π * α * n) ^ 2) =
        ∑ R ∈ Finset.range q, Φ (Real.sin (π * (R + τ R) / q) ^ 2) := by
  obtain ⟨hq1, hcop, β, hβ, hα, hqQ⟩ := h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hQ0 : 0 < Q := by linarith
  set N := ⌊y⌋
  have hfl : ⌊y + q⌋ = N + q := by
    have := Int.floor_add_intCast y (q : ℤ); push_cast at this; exact this
  rw [hfl]
  set S := Finset.Ioc N (N + q)
  set c : ℝ := N + (q + 1) / 2
  have hdist : ∀ n ∈ S, |(n : ℝ) - c| ≤ q / 2 := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have h1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : N + 1 ≤ n)
    have h2 : (n : ℝ) ≤ N + q := by exact_mod_cast hn.2
    rw [abs_le]; constructor <;> simp only [c] <;> linarith
  set w := β * c / Q
  set c₀ := round w
  set s₀ := w - c₀
  have hs₀ : |s₀| ≤ 1 / 2 := abs_sub_round w
  set τn := fun n : ℤ => s₀ + β * (n - c) / Q
  have hsmall : ∀ n ∈ S, |β * (n - c) / Q| ≤ 1 / 2 := by
    intro n hn
    rw [abs_div, abs_mul, abs_of_pos hQ0, div_le_iff₀ hQ0]
    calc |β| * |(n : ℝ) - c| ≤ 1 * (q / 2) :=
          mul_le_mul hβ (hdist n hn) (abs_nonneg _) zero_le_one
      _ ≤ 1 / 2 * Q := by linarith
  have hkey : ∀ n : ℤ, π * α * n = π * ((a * n + c₀ : ℤ) + τn n) / q := by
    intro n
    simp only [τn, s₀, w, hα]
    push_cast
    field_simp
    ring
  -- Choose the orientation `σ = ±1` so that `s = σ s₀ ≥ 0`.
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℤ, σ * σ = 1 ∧ 0 ≤ (σ : ℝ) * s₀ := by
    rcases le_or_gt 0 s₀ with h0 | h0
    · exact ⟨1, by norm_num, by simpa using h0⟩
    · exact ⟨-1, by norm_num, by push_cast; linarith⟩
  have hσr : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
  have hσabs : |(σ : ℝ)| = 1 := by
    have : |(σ : ℝ)| * |(σ : ℝ)| = 1 := by rw [← abs_mul, hσr, abs_one]
    nlinarith [abs_nonneg (σ : ℝ)]
  set s := (σ : ℝ) * s₀
  have hs1 : s ≤ 1 / 2 := by
    calc s ≤ |s| := le_abs_self _
      _ = |s₀| := by simp only [s, abs_mul, hσabs, one_mul]
      _ ≤ 1 / 2 := hs₀
  set τ' := fun n : ℤ => (σ : ℝ) * τn n
  have hτ' : ∀ n ∈ S, τ' n ∈ Icc (s - 1 / 2) (s + 1 / 2) := by
    intro n hn
    have hb := hsmall n hn
    have : |(σ : ℝ) * (β * (n - c) / Q)| ≤ 1 / 2 := by rw [abs_mul, hσabs, one_mul]; exact hb
    rw [abs_le] at this
    simp only [τ', τn, s, mul_add, mem_Icc]
    constructor <;> linarith [this.1, this.2]
  set m := fun n : ℤ => σ * (a * n + c₀)
  set R := fun n : ℤ => (m n % (q : ℤ)).toNat
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq1
  have hRlt : ∀ n, R n < q := by
    intro n; simp only [R]
    have h1 := Int.emod_nonneg (m n) hqz.ne'
    have h2 := Int.emod_lt_of_pos (m n) hqz
    omega
  have hRcast : ∀ n, ((R n : ℕ) : ℤ) = m n % q := fun n =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqz.ne')
  -- Each term only depends on the residue.
  have hterm : ∀ n : ℤ, Φ (Real.sin (π * α * n) ^ 2) = Φ (Real.sin (π * (R n + τ' n) / q) ^ 2) := by
    intro n
    apply congrArg Φ
    rw [hkey]
    have hm : (a * n + c₀ : ℤ) = σ * (q * (m n / q) + (R n : ℤ)) := by
      rw [hRcast, Int.mul_ediv_add_emod]; simp only [m]; rw [← mul_assoc, hσ, one_mul]
    have harg : π * (((a * n + c₀ : ℤ) : ℝ) + τn n) / q =
        (σ : ℝ) * (π * ((R n : ℝ) + τ' n) / q + ((m n / q : ℤ) : ℝ) * π) := by
      rw [hm]; push_cast; simp only [τ']; field_simp; ring_nf
      rw [show (σ : ℝ) ^ 2 = 1 by rw [sq, hσr]]; ring
    rw [harg]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hσ with hs | hs <;>
    · subst hs; push_cast
      simp only [one_mul, neg_one_mul, Real.sin_neg, neg_sq]
      rw [sin_sq_add_int_mul_pi]
  -- Reindex by residues.
  set τR := fun r : ℕ => if hr : ∃ n ∈ S, R n = r then τ' hr.choose else s
  have hinj : Set.InjOn R S := by
    intro n hn n' hn' hR
    have hmod : m n % q = m n' % q := by rw [← hRcast, ← hRcast]; exact congrArg _ hR
    have hdvd : (q : ℤ) ∣ a * (n - n') := by
      have h1 : (q : ℤ) ∣ m n - m n' := Int.ModEq.dvd hmod.symm
      have : m n - m n' = σ * (a * (n - n')) := by simp only [m]; ring
      rw [this] at h1
      have h2 : (q : ℤ) ∣ σ * (σ * (a * (n - n'))) := dvd_mul_of_dvd_right h1 σ
      rwa [← mul_assoc, hσ, one_mul] at h2
    have hd : (q : ℤ) ∣ n - n' := hcop.symm.dvd_of_dvd_mul_left hdvd
    simp only [S, Finset.coe_Ioc, Set.mem_Ioc] at hn hn'
    obtain ⟨t, ht⟩ := hd
    have : t = 0 := by
      by_contra ht0
      rcases lt_or_gt_of_ne ht0 with h | h
      · have : (q : ℤ) * t ≤ -q := by nlinarith
        omega
      · have : (q : ℤ) ≤ q * t := by nlinarith
        omega
    subst this; omega
  have hτR : ∀ n ∈ S, τR (R n) = τ' n := by
    intro n hn
    have hex : ∃ n' ∈ S, R n' = R n := ⟨n, hn, rfl⟩
    simp only [τR, dif_pos hex]
    have := hex.choose_spec
    rw [hinj this.1 hn this.2]
  refine ⟨s, hσs, hs1, τR, fun r => ?_, ?_⟩
  · simp only [τR]
    split_ifs with hr
    · exact hτ' _ hr.choose_spec.1
    · exact ⟨by linarith, by linarith⟩
  · rw [Finset.sum_congr rfl fun n _ => hterm n]
    refine Finset.sum_nbij R (fun n _ => Finset.mem_range.2 (hRlt n)) hinj ?_ ?_
    · have hcard : (Finset.range q).card ≤ S.card := by
        simp only [S, Int.card_Ioc, Finset.card_range]; omega
      intro r hr
      obtain ⟨n, hn, hrn⟩ := Finset.surj_on_of_inj_on_of_card_le (fun n _ => R n)
        (fun n _ => Finset.mem_range.2 (hRlt n)) (fun n n' hn hn' h => hinj hn hn' h) hcard r hr
      exact ⟨n, hn, hrn.symm⟩
    · intro n hn; rw [hτR n hn]


theorem residue_form {α Q : ℝ} {a : ℤ} {q : ℕ} (h : Approx α a q Q) (y A C : ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 / 2 ∧ ∃ τ : ℕ → ℝ, (∀ R, τ R ∈ Icc (s - 1 / 2) (s + 1 / 2)) ∧
      ∑ n ∈ Finset.Ioc ⌊y⌋ ⌊y + q⌋, min A (C / Real.sin (π * α * n) ^ 2) =
        ∑ R ∈ Finset.range q, min A (C * fq q (R + τ R)) := by
  obtain ⟨s, hs0, hs1, τ, hτ, heq⟩ := residue_formΦ h y (fun t => min A (C / t))
  exact ⟨s, hs0, hs1, τ, hτ, by rw [heq]; simp only [fq, mul_one_div]⟩

/-- **[H, Lemma 4.1.1]** -/
theorem lemma_4_1_1 {α Q : ℝ} {a : ℤ} {q : ℕ} (h : Approx α a q Q) (y : ℝ) {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∑ n ∈ Finset.Ioc ⌊y⌋ ⌊y + q⌋, min A (C / Real.sin (π * α * n) ^ 2) ≤
      min (2 * A + 6 * q ^ 2 / π ^ 2 * C) (3 * A + 4 * q / π * √(A * C)) := by
  obtain ⟨s, hs0, hs1, τ, hτ, heq⟩ := residue_form h y A C
  rw [heq]
  exact le_min (core_bound₁ h.1 hs0 hs1 hA hC τ hτ) (core_bound₂ h.1 hs0 hs1 hA hC τ hτ)


/-- `min(A, C/t)`, read as `A` at `t = 0` (so `minA A C (sin² θ)` is the honest
`min(A, C/sin² θ)`, even at `sin θ = 0`). -/
noncomputable def minA (A C t : ℝ) : ℝ := if t = 0 then A else min A (C / t)

theorem minA_le (A C t : ℝ) (_hA : 0 ≤ A) : minA A C t ≤ A := by
  unfold minA; split_ifs <;> simp

theorem minA_nonneg {A C t : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (ht : 0 ≤ t) : 0 ≤ minA A C t := by
  unfold minA; split_ifs; exacts [hA, le_min hA (div_nonneg hC ht)]

theorem min_le_minA {A C t : ℝ} (_hA : 0 ≤ A) : min A (C / t) ≤ minA A C t := by
  unfold minA; split_ifs with h
  · exact min_le_left _ _
  · exact le_rfl

/-- **[H, Lemma 4.1.1]**, with the summand read as `A` where `sin(παn) = 0` (`minA`).  Since
`min A (C / 0) = 0` in Lean, this is stronger than `lemma_4_1_1`, and it is the form needed
for bounding sums of `|T_m|` [H, (4.13)–(4.14)]. -/
theorem lemma_4_1_1' {α Q : ℝ} {a : ℤ} {q : ℕ} (h : Approx α a q Q) (y : ℝ) {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∑ n ∈ Finset.Ioc ⌊y⌋ ⌊y + q⌋, minA A C (Real.sin (π * α * n) ^ 2) ≤
      min (2 * A + 6 * q ^ 2 / π ^ 2 * C) (3 * A + 4 * q / π * √(A * C)) := by
  obtain ⟨s, hs0, hs1, τ, hτ, heq⟩ := residue_formΦ h y (minA A C)
  rw [heq]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast h.1
  have hF0 : ∀ R : ℕ, 0 ≤ minA A C (Real.sin (π * (R + τ R) / q) ^ 2) :=
    fun _ => minA_nonneg hA hC (sq_nonneg _)
  have hFA : ∀ R : ℕ, minA A C (Real.sin (π * (R + τ R) / q) ^ 2) ≤ A :=
    fun _ => minA_le _ _ _ hA
  have hFC : ∀ R : ℕ, 1 ≤ R → R + 2 ≤ q →
      minA A C (Real.sin (π * (R + τ R) / q) ^ 2) ≤ C * fq q (R + τ R) := by
    intro R h1 h2
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast h1
    have hR2 : (R : ℝ) + 2 ≤ q := by exact_mod_cast h2
    obtain ⟨t1, t2⟩ := hτ R
    have hpos : 0 < Real.sin (π * (R + τ R) / q) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · apply div_pos (mul_pos Real.pi_pos (by linarith)) hq0
      · rw [div_lt_iff₀ hq0]; nlinarith [Real.pi_pos]
    unfold minA
    rw [if_neg (by positivity)]
    exact (min_le_right _ _).trans (le_of_eq (by rw [fq, mul_one_div]))
  exact le_min (core_bound₁' h.1 hs0 hs1 hA hC τ hτ _ hF0 hFA hFC)
    (core_bound₂' h.1 hs0 hs1 hA hC τ hτ _ hF0 hFA hFC)

/-! ## Taylor bounds and the inequalities for Lemma 4.1.2 -/

/-- Comparison of functions with the same value at `0` via their derivatives on `[0, ∞)`. -/
theorem le_of_hasDerivAt_le {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : f 0 ≤ g 0) (h : ∀ x, 0 ≤ x → f' x ≤ g' x)
    {x : ℝ} (hx : 0 ≤ x) : f x ≤ g x := by
  have hmono : MonotoneOn (fun x => g x - f x) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ => ((hg y).sub (hf y)).continuousAt.continuousWithinAt)
      (fun y _ => ((hg y).sub (hf y)).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Ici] at hy
    linarith [h y (le_of_lt hy)]
  have := hmono Set.self_mem_Ici hx hx
  simp only at this
  linarith

/-- Derivative of `y ^ (n+1)`, proved by induction to avoid platform `hasDerivAt_pow` quirks. -/
theorem hasDerivAt_pow' : ∀ n : ℕ, ∀ x : ℝ,
    HasDerivAt (fun y : ℝ => y ^ (n + 1)) ((n + 1 : ℝ) * x ^ n) x := by
  intro n
  induction n with
  | zero =>
    intro x
    have hfun : (fun y : ℝ => y ^ (0 + 1)) = fun y : ℝ => y := by
      funext y; simp [pow_one]
    have hnum : ((0 : ℕ) + 1 : ℝ) * x ^ 0 = (1 : ℝ) := by simp
    rw [hfun, hnum]
    exact hasDerivAt_id x
  | succ k ih =>
    intro x
    have h1 := ih x
    have h2 : HasDerivAt (fun y : ℝ => y * y ^ (k + 1))
        ((1 : ℝ) * x ^ (k + 1) + x * ((k + 1 : ℝ) * x ^ k)) x :=
      (hasDerivAt_id (x : ℝ)).mul h1
    have heq : (fun y : ℝ => y ^ (k + 1 + 1)) = fun y : ℝ => y * y ^ (k + 1) := by
      funext y; exact pow_succ' y (k + 1)
    rw [heq]
    rw [show ((k + 1 : ℕ) + 1 : ℝ) * x ^ (k + 1) =
        (1 : ℝ) * x ^ (k + 1) + x * ((k + 1 : ℝ) * x ^ k) by
      push_cast; rw [pow_succ' x k]; ring]
    exact h2

/-- Derivative of the constant `1`, avoiding platform `hasDerivAt_const` quirks. -/
theorem hasDerivAt_one' (x : ℝ) : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := by
  have hb := (hasDerivAt_id (x : ℝ)).mul_const (0 : ℝ)
  simp at hb
  have hc := hb.add_const (1 : ℝ)
  simp at hc
  exact hc

/-- `HasDerivAt.sub` with a beta-reduced conclusion (platform-friendly). -/
theorem hasDerivAt_sub' {f₁ f₂ : ℝ → ℝ} {f₁' f₂' : ℝ} {x : ℝ}
    (h₁ : HasDerivAt f₁ f₁' x) (h₂ : HasDerivAt f₂ f₂' x) :
    HasDerivAt (fun y : ℝ => f₁ y - f₂ y) (f₁' - f₂') x := by
  have h := h₁.sub h₂
  rw [show (f₁ - f₂) = fun y : ℝ => f₁ y - f₂ y by
    funext y; simp [Pi.sub_apply]] at h
  exact h

/-- `HasDerivAt.add` with a beta-reduced conclusion (platform-friendly). -/
theorem hasDerivAt_add' {f₁ f₂ : ℝ → ℝ} {f₁' f₂' : ℝ} {x : ℝ}
    (h₁ : HasDerivAt f₁ f₁' x) (h₂ : HasDerivAt f₂ f₂' x) :
    HasDerivAt (fun y : ℝ => f₁ y + f₂ y) (f₁' + f₂') x := by
  have h := h₁.add h₂
  rw [show (f₁ + f₂) = fun y : ℝ => f₁ y + f₂ y by
    funext y; simp [Pi.add_apply]] at h
  exact h

theorem sin_ge_deg3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  refine le_of_hasDerivAt_le (f := fun x => x - x ^ 3 / 6) (g := Real.sin)
    (f' := fun x => 1 - x ^ 2 / 2) (g' := Real.cos)
    (fun x => ?_) Real.hasDerivAt_sin (by simp) (fun x _ => one_sub_sq_div_two_le_cos) hx
  have hc := hasDerivAt_sub' (hasDerivAt_id x) ((hasDerivAt_pow' 2 x).div_const 6)
  norm_num at hc
  rw [show (1 : ℝ) - 3 * x ^ 2 / 6 = 1 - x ^ 2 / 2 by ring] at hc
  exact hc

theorem cos_le_deg4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  refine le_of_hasDerivAt_le (f := Real.cos) (g := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24)
    (f' := fun x => -Real.sin x) (g' := fun x => -x + x ^ 3 / 6)
    Real.hasDerivAt_cos (fun x => ?_) (by simp) (fun x hx => by linarith [sin_ge_deg3 hx]) hx
  have hc := hasDerivAt_add' (hasDerivAt_sub' (hasDerivAt_one' x)
      ((hasDerivAt_pow' 1 x).div_const 2)) ((hasDerivAt_pow' 3 x).div_const 24)
  norm_num at hc
  rw [show (-x + 4 * x ^ 3 / 24) = -x + x ^ 3 / 6 by ring] at hc
  exact hc

theorem sin_le_deg5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  refine le_of_hasDerivAt_le (f := Real.sin) (g := fun x => x - x ^ 3 / 6 + x ^ 5 / 120)
    (f' := Real.cos) (g' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24)
    Real.hasDerivAt_sin (fun x => ?_) (by simp) (fun x hx => cos_le_deg4 hx) hx
  have hc := hasDerivAt_add' (hasDerivAt_sub' (hasDerivAt_id x)
      ((hasDerivAt_pow' 2 x).div_const 6)) ((hasDerivAt_pow' 4 x).div_const 120)
  norm_num at hc
  rw [show (1 : ℝ) - 3 * x ^ 2 / 6 + 5 * x ^ 4 / 120 = 1 - x ^ 2 / 2 + x ^ 4 / 24 by ring] at hc
  exact hc

theorem cos_ge_deg6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  refine le_of_hasDerivAt_le (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
    (g := Real.cos) (f' := fun x => -x + x ^ 3 / 6 - x ^ 5 / 120)
    (g' := fun x => -Real.sin x) (fun x => ?_) Real.hasDerivAt_cos (by simp)
    (fun x hx => by linarith [sin_le_deg5 hx]) hx
  have hc := hasDerivAt_sub' (hasDerivAt_add' (hasDerivAt_sub' (hasDerivAt_one' x)
      ((hasDerivAt_pow' 1 x).div_const 2)) ((hasDerivAt_pow' 3 x).div_const 24))
    ((hasDerivAt_pow' 5 x).div_const 720)
  norm_num at hc
  rw [show (-x + 4 * x ^ 3 / 24 - 6 * x ^ 5 / 720) = -x + x ^ 3 / 6 - x ^ 5 / 120 by ring] at hc
  exact hc

theorem sin_ge_deg7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  refine le_of_hasDerivAt_le (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)
    (g := Real.sin) (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
    (g' := Real.cos) (fun x => ?_) Real.hasDerivAt_sin (by simp) (fun x hx => cos_ge_deg6 hx) hx
  have hc := hasDerivAt_sub' (hasDerivAt_add' (hasDerivAt_sub' (hasDerivAt_id x)
      ((hasDerivAt_pow' 2 x).div_const 6)) ((hasDerivAt_pow' 4 x).div_const 120))
    ((hasDerivAt_pow' 6 x).div_const 5040)
  norm_num at hc
  rw [show (1 : ℝ) - 3 * x ^ 2 / 6 + 5 * x ^ 4 / 120 - 7 * x ^ 6 / 5040
      = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 by ring] at hc
  exact hc


theorem cos_le_deg8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  refine le_of_hasDerivAt_le (f := Real.cos)
    (g := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)
    (f' := fun x => -Real.sin x) (g' := fun x => -x + x ^ 3 / 6 - x ^ 5 / 120 + x ^ 7 / 5040)
    Real.hasDerivAt_cos (fun x => ?_) (by simp) (fun x hx => by linarith [sin_ge_deg7 hx]) hx
  have hc := hasDerivAt_add' (hasDerivAt_sub' (hasDerivAt_add' (hasDerivAt_sub' (hasDerivAt_one' x)
      ((hasDerivAt_pow' 1 x).div_const 2)) ((hasDerivAt_pow' 3 x).div_const 24))
      ((hasDerivAt_pow' 5 x).div_const 720)) ((hasDerivAt_pow' 7 x).div_const 40320)
  norm_num at hc
  rw [show (-x + 4 * x ^ 3 / 24 - 6 * x ^ 5 / 720 + 8 * x ^ 7 / 40320)
      = -x + x ^ 3 / 6 - x ^ 5 / 120 + x ^ 7 / 5040 by ring] at hc
  exact hc

/-- `x cot x ≤ 1 - x²/3` for `0 < x ≤ π/2`, in the form `x cos x ≤ (1 - x²/3) sin x`. -/
theorem mul_cos_le₁ {x : ℝ} (hx : 0 < x) (hx1 : x ≤ π / 2) :
    x * Real.cos x ≤ (1 - x ^ 2 / 3) * Real.sin x := by
  have hx2 : x ≤ 1571 / 1000 := hx1.trans (by linarith [Real.pi_lt_d4])
  have hc := cos_le_deg4 hx.le
  have hs := sin_ge_deg7 hx.le
  have hk : 0 ≤ 1 - x ^ 2 / 3 := by nlinarith
  have hpoly : x * (1 - x ^ 2 / 2 + x ^ 4 / 24) ≤
      (1 - x ^ 2 / 3) * (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) := by
    have h : (1 - x ^ 2 / 3) * (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) -
        x * (1 - x ^ 2 / 2 + x ^ 4 / 24) = x ^ 5 * (1 / 45 - x ^ 2 / 336 + x ^ 4 / 15120) := by ring
    have : 0 ≤ 1 / 45 - x ^ 2 / 336 + x ^ 4 / 15120 := by nlinarith [sq_nonneg (x ^ 2)]
    nlinarith [pow_pos hx 5]
  calc x * Real.cos x ≤ x * (1 - x ^ 2 / 2 + x ^ 4 / 24) := mul_le_mul_of_nonneg_left hc hx.le
    _ ≤ _ := hpoly
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hk

/-- `x cot x ≤ 1 - x²/3 - x⁴/45` for `0 < x ≤ π/3`. -/
theorem mul_cos_le₂ {x : ℝ} (hx : 0 < x) (hx1 : x ≤ π / 3) :
    x * Real.cos x ≤ (1 - x ^ 2 / 3 - x ^ 4 / 45) * Real.sin x := by
  have hx2 : x ≤ 1048 / 1000 := hx1.trans (by linarith [Real.pi_lt_d4])
  have hc := cos_le_deg8 hx.le
  have hs := sin_ge_deg7 hx.le
  have hu : x ^ 2 ≤ 11 / 10 := by nlinarith
  have hu2 : x ^ 4 ≤ 121 / 100 := by nlinarith [pow_le_pow_left₀ (sq_nonneg x) hu 2]
  have hk : 0 ≤ 1 - x ^ 2 / 3 - x ^ 4 / 45 := by linarith
  have hpoly : x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) ≤
      (1 - x ^ 2 / 3 - x ^ 4 / 45) * (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) := by
    have h : (1 - x ^ 2 / 3 - x ^ 4 / 45) * (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) -
        x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) =
        x ^ 7 * (2 / 945 - 29 * x ^ 2 / 201600 + x ^ 4 / 226800) := by ring
    have : 0 ≤ 2 / 945 - 29 * x ^ 2 / 201600 + x ^ 4 / 226800 := by nlinarith [sq_nonneg (x ^ 2)]
    nlinarith [pow_pos hx 7]
  calc x * Real.cos x ≤ x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) :=
        mul_le_mul_of_nonneg_left hc hx.le
    _ ≤ _ := hpoly
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hk

/-- `t² ≤ (1 + t²/3 + t⁴/10) sin² t` for `0 < t ≤ π/3`. -/
theorem sq_le_sin_sq₁ {t : ℝ} (ht : 0 < t) (ht1 : t ≤ π / 3) :
    t ^ 2 ≤ (1 + t ^ 2 / 3 + t ^ 4 / 10) * Real.sin t ^ 2 := by
  have ht2 : t ≤ 1048 / 1000 := ht1.trans (by linarith [Real.pi_lt_d4])
  have hs := sin_ge_deg7 ht.le
  set L := t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040
  have hL0 : 0 ≤ L := by
    have : t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 =
        t * (1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040) := by ring
    simp only [L]; rw [this]
    have : 0 ≤ 1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040 := by
      have hu : t ^ 2 ≤ 11 / 10 := by nlinarith
      have hu3 : t ^ 6 ≤ 2 := by
        have := pow_le_pow_left₀ (sq_nonneg t) hu 3
        rw [← pow_mul] at this; norm_num at this; linarith
      have : 0 ≤ t ^ 4 := by positivity
      linarith
    positivity
  have hpoly : t ^ 2 ≤ (1 + t ^ 2 / 3 + t ^ 4 / 10) * L ^ 2 := by
    have h : (1 + t ^ 2 / 3 + t ^ 4 / 10) * L ^ 2 - t ^ 2 = t ^ 6 * (t ^ 12 / 254016000 -
        121 * t ^ 10 / 381024000 + 529 * t ^ 8 / 42336000 - 5 * t ^ 6 / 18144 +
        71 * t ^ 4 / 20160 - 41 * t ^ 2 / 1890 + 1 / 30) := by simp only [L]; ring
    have hu : t ^ 2 ≤ 1099 / 1000 := by nlinarith
    have : 0 ≤ t ^ 12 / 254016000 - 121 * t ^ 10 / 381024000 + 529 * t ^ 8 / 42336000 -
        5 * t ^ 6 / 18144 + 71 * t ^ 4 / 20160 - 41 * t ^ 2 / 1890 + 1 / 30 := by
      have h6 : t ^ 6 ≤ 2 := by nlinarith [pow_le_pow_left₀ (by positivity) hu 3]
      have h10 : t ^ 10 ≤ 2 := by nlinarith [pow_le_pow_left₀ (by positivity) hu 5]
      nlinarith [pow_pos ht 12, pow_pos ht 8, pow_pos ht 4]
    nlinarith [pow_pos ht 6]
  calc t ^ 2 ≤ (1 + t ^ 2 / 3 + t ^ 4 / 10) * L ^ 2 := hpoly
    _ ≤ (1 + t ^ 2 / 3 + t ^ 4 / 10) * Real.sin t ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hs 2) (by positivity)

/-- `t² ≤ (1 + t²/3 + t⁴/15 + t⁶/20) sin² t` for `0 < t ≤ π/6`. -/
theorem sq_le_sin_sq₂ {t : ℝ} (ht : 0 < t) (ht1 : t ≤ π / 6) :
    t ^ 2 ≤ (1 + t ^ 2 / 3 + t ^ 4 / 15 + t ^ 6 / 20) * Real.sin t ^ 2 := by
  have ht2 : t ≤ 524 / 1000 := ht1.trans (by linarith [Real.pi_lt_d4])
  have hs := sin_ge_deg7 ht.le
  set L := t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040
  have hL0 : 0 ≤ L := by
    have : t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 =
        t * (1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040) := by ring
    simp only [L]; rw [this]
    have : 0 ≤ 1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040 := by
      have hu : t ^ 2 ≤ 11 / 10 := by nlinarith
      have hu3 : t ^ 6 ≤ 2 := by
        have := pow_le_pow_left₀ (sq_nonneg t) hu 3
        rw [← pow_mul] at this; norm_num at this; linarith
      have : 0 ≤ t ^ 4 := by positivity
      linarith
    positivity
  have hpoly : t ^ 2 ≤ (1 + t ^ 2 / 3 + t ^ 4 / 15 + t ^ 6 / 20) * L ^ 2 := by
    have h : (1 + t ^ 2 / 3 + t ^ 4 / 15 + t ^ 6 / 20) * L ^ 2 - t ^ 2 = t ^ 8 * (t ^ 12 / 508032000 -
        31 * t ^ 10 / 190512000 + 313 * t ^ 8 / 47628000 - 19147 * t ^ 6 / 127008000 +
        133 * t ^ 4 / 64800 - 4423 * t ^ 2 / 302400 + 149 / 3780) := by simp only [L]; ring
    have hu : t ^ 2 ≤ 275 / 1000 := by nlinarith
    have : 0 ≤ t ^ 12 / 508032000 - 31 * t ^ 10 / 190512000 + 313 * t ^ 8 / 47628000 -
        19147 * t ^ 6 / 127008000 + 133 * t ^ 4 / 64800 - 4423 * t ^ 2 / 302400 + 149 / 3780 := by
      have h6 : t ^ 6 ≤ 1 := by nlinarith [pow_le_pow_left₀ (by positivity) hu 3]
      have h10 : t ^ 10 ≤ 1 := by nlinarith [pow_le_pow_left₀ (by positivity) hu 5]
      nlinarith [pow_pos ht 12, pow_pos ht 8, pow_pos ht 4]
    nlinarith [pow_pos ht 8]
  calc t ^ 2 ≤ (1 + t ^ 2 / 3 + t ^ 4 / 15 + t ^ 6 / 20) * L ^ 2 := hpoly
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hs 2) (by positivity)

/-- **T2.** `t²/sin²t + (t/2) cot 2t ≤ 5/4` for `0 < t ≤ π/6`. -/
theorem trig_T2 {t : ℝ} (ht : 0 < t) (ht1 : t ≤ π / 6) :
    t ^ 2 / Real.sin t ^ 2 + t / 2 * (Real.cos (2 * t) / Real.sin (2 * t)) ≤ 5 / 4 := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (2 * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have ha := mul_cos_le₂ (x := 2 * t) (by linarith) (by linarith)
  have hb := sq_le_sin_sq₂ ht ht1
  have ht2 : t ^ 2 ≤ 275 / 1000 := by nlinarith [Real.pi_lt_d4]
  have h1 : t ^ 2 / Real.sin t ^ 2 ≤ 1 + t ^ 2 / 3 + t ^ 4 / 15 + t ^ 6 / 20 := by
    rw [div_le_iff₀ (by positivity)]; exact hb
  have h2 : t / 2 * (Real.cos (2 * t) / Real.sin (2 * t)) ≤
      1 / 4 * (1 - (2 * t) ^ 2 / 3 - (2 * t) ^ 4 / 45) := by
    have := mul_le_mul_of_nonneg_left (div_le_iff₀ hs2 |>.2 ha) (by norm_num : (0:ℝ) ≤ 1 / 4)
    calc t / 2 * (Real.cos (2 * t) / Real.sin (2 * t))
        = 1 / 4 * (2 * t * Real.cos (2 * t) / Real.sin (2 * t)) := by ring
      _ ≤ _ := this
  nlinarith [pow_pos ht 4, pow_pos ht 6]

/-- **T3.** `t²/sin²t + t cot(3t/2) ≤ 5/3` for `0 < t ≤ π/3`. -/
theorem trig_T3 {t : ℝ} (ht : 0 < t) (ht1 : t ≤ π / 3) :
    t ^ 2 / Real.sin t ^ 2 + t * (Real.cos (3 * t / 2) / Real.sin (3 * t / 2)) ≤ 5 / 3 := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  have hs3 : 0 < Real.sin (3 * t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have ha := mul_cos_le₁ (x := 3 * t / 2) (by linarith) (by linarith)
  have hb := sq_le_sin_sq₁ ht ht1
  have ht2 : t ^ 2 ≤ 1099 / 1000 := by nlinarith [Real.pi_lt_d4]
  have h1 : t ^ 2 / Real.sin t ^ 2 ≤ 1 + t ^ 2 / 3 + t ^ 4 / 10 := by
    rw [div_le_iff₀ (by positivity)]; exact hb
  have h2 : t * (Real.cos (3 * t / 2) / Real.sin (3 * t / 2)) ≤
      2 / 3 * (1 - (3 * t / 2) ^ 2 / 3) := by
    have := mul_le_mul_of_nonneg_left (div_le_iff₀ hs3 |>.2 ha) (by norm_num : (0:ℝ) ≤ 2 / 3)
    calc t * (Real.cos (3 * t / 2) / Real.sin (3 * t / 2))
        = 2 / 3 * (3 * t / 2 * Real.cos (3 * t / 2) / Real.sin (3 * t / 2)) := by ring
      _ ≤ _ := this
  nlinarith [pow_pos ht 4]


/-! ## Lemma 4.1.2 -/

/-- Midpoint sums at integer points: `∑_{r=2}^{L} f_q(r) ≤ (q/π) cot(3π/2q)` for `2L + 1 ≤ q`. -/
theorem sum_fq_int_le {q : ℝ} {L : ℕ} (hq : 3 ≤ q) (hL : 2 * (L : ℝ) + 1 ≤ q) :
    ∑ r ∈ Finset.Icc 2 L, fq q r ≤
      q / π * (Real.cos (3 * π / (2 * q)) / Real.sin (3 * π / (2 * q))) := by
  have hq0 : 0 < q := by linarith
  have hcot0 : 0 ≤ Real.cos (3 * π / (2 * q)) / Real.sin (3 * π / (2 * q)) := by
    have h1 : 3 * π / (2 * q) ≤ π / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
    have h0 : 0 < 3 * π / (2 * q) := by positivity
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩)
      (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).le
  rcases Nat.lt_or_ge L 2 with hL2 | hL2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (by positivity) hcot0
  have hHH : ∀ r ∈ Finset.Icc 2 L, fq q r ≤ ∫ u in ((r : ℝ) - 1 / 2)..(r + 1 / 2), fq q u := by
    intro r hr
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.1 hr).1
    have hrL : (r : ℝ) ≤ L := by exact_mod_cast (Finset.mem_Icc.1 hr).2
    exact (convexOn_fq hq0).le_integral_of_midpoint (m := r)
      (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (continuousOn_fq hq0 (by linarith) (by linarith))
  have hsum : ∑ r ∈ Finset.Icc 2 L, ∫ u in ((r : ℝ) - 1 / 2)..(r + 1 / 2), fq q u =
      ∫ u in (3 / 2 : ℝ)..(L + 1 / 2), fq q u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := fq q) (a := fun k : ℕ => (k : ℝ) + 3 / 2) (n := L - 1) fun k hk => by
        have hk2 : k + 2 ≤ L := by omega
        have : (k : ℝ) + 2 ≤ L := by exact_mod_cast hk2
        have hc := continuousOn_fq hq0 (a := (k : ℝ) + 3 / 2) (b := (k : ℝ) + 3 / 2 + 1)
          (by positivity) (by linarith)
        show IntervalIntegrable (fq q) MeasureTheory.volume ((k : ℝ) + 3 / 2)
          (((k + 1 : ℕ) : ℝ) + 3 / 2)
        push_cast; ring_nf at hc ⊢
        exact hc.intervalIntegrable_of_Icc (by linarith)
    simp only [Nat.cast_zero, zero_add] at h
    rw [show ((L - 1 : ℕ) : ℝ) + 3 / 2 = L + 1 / 2 by rw [Nat.cast_sub (by omega)]; ring] at h
    rw [← h]
    refine Finset.sum_bij (fun r _ => r - 2) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨k + 2, by simp only [Finset.mem_Icc]; omega, by simp⟩
    · intro r hr; simp only [Finset.mem_Icc] at hr
      push_cast [Nat.cast_sub hr.1]; ring_nf
  have hLq : ∫ u in (3 / 2 : ℝ)..(L + 1 / 2), fq q u ≤ ∫ u in (3 / 2 : ℝ)..(q / 2), fq q u := by
    have hL1 : (3 / 2 : ℝ) ≤ L + 1 / 2 := by
      have : (2 : ℝ) ≤ L := by exact_mod_cast hL2
      linarith
    have e := intervalIntegral.integral_add_adjacent_intervals (a := (3 / 2 : ℝ))
      (b := (L : ℝ) + 1 / 2) (c := q / 2) (μ := MeasureTheory.volume)
      ((continuousOn_fq hq0 (by norm_num) (by linarith)).intervalIntegrable_of_Icc hL1)
      ((continuousOn_fq hq0 (by linarith) (by linarith)).intervalIntegrable_of_Icc
        (by linarith))
    have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
      (show (L : ℝ) + 1 / 2 ≤ q / 2 by linarith) fun u _ => fq_nonneg q u
    linarith
  calc ∑ r ∈ Finset.Icc 2 L, fq q r
      ≤ ∑ r ∈ Finset.Icc 2 L, ∫ u in ((r : ℝ) - 1 / 2)..(r + 1 / 2), fq q u :=
        Finset.sum_le_sum hHH
    _ ≤ ∫ u in (3 / 2 : ℝ)..(q / 2), fq q u := hsum ▸ hLq
    _ = _ := by
        rw [integral_fq hq0 (by norm_num) (by linarith) (by linarith)]
        rw [show π * (q / 2) / q = π / 2 by field_simp, Real.cos_pi_div_two,
          show π * (3 / 2) / q = 3 * π / (2 * q) by ring]
        simp


/-- Split residues `1, …, q-1` into low `r ≤ (q-1)/2` and high `q - k`, `k ≤ q/2`. -/
theorem sum_Icc_low_high (F : ℕ → ℝ) (q : ℕ) (hq : 1 ≤ q) :
    ∑ R ∈ Finset.Icc 1 (q - 1), F R =
      ∑ r ∈ Finset.Icc 1 ((q - 1) / 2), F r + ∑ k ∈ Finset.Icc 1 (q / 2), F (q - k) := by
  have hIcc : ∀ n, Finset.Icc 1 n = Finset.Ioc 0 n := fun n => by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc, hIcc, hIcc, ← Finset.sum_Ioc_consecutive F (Nat.zero_le ((q - 1) / 2))
    (by omega : (q - 1) / 2 ≤ q - 1)]
  congr 1
  refine Finset.sum_bij (fun R _ => q - R) ?_ ?_ ?_ ?_
  · intro R hR; simp only [Finset.mem_Ioc] at hR ⊢; omega
  · intro a ha b hb hab; simp only [Finset.mem_Ioc] at ha hb; omega
  · intro k hk; simp only [Finset.mem_Ioc] at hk
    exact ⟨q - k, by simp only [Finset.mem_Ioc]; omega, by omega⟩
  · intro R hR; simp only [Finset.mem_Ioc] at hR; show F R = F (q - (q - R)); congr 1; omega

set_option maxHeartbeats 800000 in
/-- **Core of Lemma 4.1.2.**  Residues `1, …, q-1` with shifts `τ_R ∈ [0, 1/2]`. -/
theorem core_4_1_2 {q : ℕ} (hq : 1 ≤ q) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (τ : ℕ → ℝ)
    (hτ : ∀ R, τ R ∈ Icc (0 : ℝ) (1 / 2)) :
    ∑ R ∈ Finset.Icc 1 (q - 1), min A (C * fq q (R + τ R)) ≤
      min (20 / (3 * π ^ 2) * C * q ^ 2) (2 * A + 4 * q / π * √(A * C)) := by
  have hb1 : 0 ≤ 20 / (3 * π ^ 2) * C * q ^ 2 := by positivity
  have hb2 : 0 ≤ 4 * q / π * √(A * C) := by positivity
  rcases Nat.lt_or_ge q 3 with hq3 | hq3
  · interval_cases q
    · simp only [Nat.sub_self, Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.sum_empty]
      exact le_min hb1 (by linarith)
    · simp only [show (2 : ℕ) - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
      have hval : fq ((2 : ℕ) : ℝ) (1 / 2) = 2 := by
        unfold fq
        rw [show π * (1 / 2) / ((2 : ℕ) : ℝ) = π / 4 by push_cast; ring, Real.sin_pi_div_four]
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hle : fq ((2 : ℕ) : ℝ) (((1 : ℕ) : ℝ) + τ 1) ≤ 2 := by
        rw [← hval]
        exact fq_le_of_between (by norm_num) (by norm_num) (by push_cast; linarith [(hτ 1).1])
          (by push_cast; linarith [(hτ 1).2])
      have hpi : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      have h80 : 2 * C ≤ 20 / (3 * π ^ 2) * C * ((2 : ℕ) : ℝ) ^ 2 := by
        rw [show 20 / (3 * π ^ 2) * C * ((2 : ℕ) : ℝ) ^ 2 = 80 / (3 * π ^ 2) * C by push_cast; ring]
        have : 2 ≤ 80 / (3 * π ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
        nlinarith
      refine le_min ?_ ?_
      · exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hle hC).trans (by linarith))
      · exact (min_le_left _ _).trans (by linarith)
  set F := fun R : ℕ => min A (C * fq q (R + τ R))
  set G := fun u : ℝ => min A (C * fq q u)
  show ∑ R ∈ Finset.Icc 1 (q - 1), F R ≤ _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set L := (q - 1) / 2
  set K := q / 2
  have hLq : 2 * (L : ℝ) + 1 ≤ q := by exact_mod_cast (by omega : 2 * L + 1 ≤ q)
  have hKq : 2 * (K : ℝ) ≤ q := by exact_mod_cast (by omega : 2 * K ≤ q)
  -- Pointwise bounds.
  have hlow : ∀ r ∈ Finset.Icc 1 L, F r ≤ G r := by
    intro r hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.1 hr).1
    have hrL : (r : ℝ) ≤ L := by exact_mod_cast (Finset.mem_Icc.1 hr).2
    refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ hC)
    exact fq_le_of_between hq0 (by linarith) (by linarith [(hτ r).1]) (by linarith [(hτ r).2])
  have hhigh : ∀ k ∈ Finset.Icc 1 K, F (q - k) ≤ G (k - 1 / 2) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 hk).1
    have hkK : (k : ℝ) ≤ K := by exact_mod_cast (Finset.mem_Icc.1 hk).2
    have hkq : k ≤ q := by have := (Finset.mem_Icc.1 hk).2; omega
    refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ hC)
    have hsym : fq q (((q - k : ℕ) : ℝ) + τ (q - k)) = fq q (k - τ (q - k)) := by
      unfold fq
      rw [Nat.cast_sub hkq, show π * ((q : ℝ) - k + τ (q - k)) / q =
        π - π * (k - τ (q - k)) / q by field_simp; ring, Real.sin_pi_sub]
    show fq q (((q - k : ℕ) : ℝ) + τ (q - k)) ≤ fq q (k - 1 / 2)
    rw [hsym]
    exact fq_le_of_between hq0 (by linarith) (by linarith [(hτ (q - k)).2])
      (by linarith [(hτ (q - k)).1])
  rw [sum_Icc_low_high F q hq]
  have hS1 := Finset.sum_le_sum hlow
  have hS2 := Finset.sum_le_sum hhigh
  refine le_min ?_ ?_
  · -- First bound.
    have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq3
    have hL1 : 1 ≤ L := by omega
    have hK1 : 1 ≤ K := by omega
    have hlowC : ∑ r ∈ Finset.Icc 1 L, G r ≤ C * (fq q 1 + ∑ r ∈ Finset.Icc 2 L, fq q r) := by
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (by simp; omega : 1 ∈ Finset.Icc 1 L)]
      rw [show Finset.Icc 1 L \ {1} = Finset.Icc 2 L by ext x; simp; omega, mul_add,
        Finset.mul_sum]
      refine add_le_add ?_ (Finset.sum_le_sum fun r _ => min_le_right _ _)
      show G ((1 : ℕ) : ℝ) ≤ C * fq q 1
      rw [Nat.cast_one]; exact min_le_right _ _
    have hhighC : ∑ k ∈ Finset.Icc 1 K, G (k - 1 / 2) ≤
        C * (fq q (1 / 2) + ∑ k ∈ Finset.Icc 2 K, fq q (k - 1 / 2)) := by
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (by simp; omega : 1 ∈ Finset.Icc 1 K)]
      rw [show Finset.Icc 1 K \ {1} = Finset.Icc 2 K by ext x; simp; omega, mul_add,
        Finset.mul_sum]
      refine add_le_add ?_ (Finset.sum_le_sum fun k _ => min_le_right _ _)
      show G (((1 : ℕ) : ℝ) - 1 / 2) ≤ C * fq q (1 / 2)
      rw [Nat.cast_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact min_le_right _ _
    have hI1 := sum_fq_le (by linarith : (2 : ℝ) < q) (by linarith : (K : ℝ) ≤ q / 2)
    have hI1' := sum_fq_int_le hqr hLq
    -- T2 and T3.
    have hT2 : fq q (1 / 2) + q / π * (Real.cos (π / q) / Real.sin (π / q)) ≤ 5 * q ^ 2 / π ^ 2 := by
      obtain ⟨t, ht⟩ : ∃ t, t = π / (2 * q) := ⟨_, rfl⟩
      have ht0 : 0 < t := by rw [ht]; positivity
      have ht1 : t ≤ π / 6 := by
        rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
      have key := trig_T2 ht0 ht1
      have e1 : fq q (1 / 2) = 1 / Real.sin t ^ 2 := by simp only [fq, ht]; ring_nf
      have e2 : π / q = 2 * t := by rw [ht]; field_simp
      have e3 : (q : ℝ) / π = 1 / (2 * t) := by rw [ht]; field_simp
      have e4 : 5 * (q : ℝ) ^ 2 / π ^ 2 = 5 / 4 / t ^ 2 := by rw [ht]; field_simp; ring
      rw [e1, e2, e3, e4, le_div_iff₀ (by positivity)]
      have h2t : t ^ 2 * (1 / (2 * t)) = t / 2 := by field_simp
      calc (1 / Real.sin t ^ 2 + 1 / (2 * t) * (Real.cos (2 * t) / Real.sin (2 * t))) * t ^ 2
          = t ^ 2 / Real.sin t ^ 2 + (t ^ 2 * (1 / (2 * t))) *
              (Real.cos (2 * t) / Real.sin (2 * t)) := by ring
        _ = _ := by rw [h2t]
        _ ≤ 5 / 4 := key
    have hT3 : fq q 1 + q / π * (Real.cos (3 * π / (2 * q)) / Real.sin (3 * π / (2 * q))) ≤
        5 * q ^ 2 / (3 * π ^ 2) := by
      obtain ⟨t, ht⟩ : ∃ t, t = π / q := ⟨_, rfl⟩
      have ht0 : 0 < t := by rw [ht]; positivity
      have ht1 : t ≤ π / 3 := by
        rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
      have key := trig_T3 ht0 ht1
      have e1 : fq q 1 = 1 / Real.sin t ^ 2 := by simp only [fq, ht]; ring_nf
      have e2 : 3 * π / (2 * q) = 3 * t / 2 := by rw [ht]; field_simp
      have e3 : (q : ℝ) / π = 1 / t := by rw [ht]; field_simp
      have e4 : 5 * (q : ℝ) ^ 2 / (3 * π ^ 2) = 5 / 3 / t ^ 2 := by rw [ht]; field_simp
      rw [e1, e2, e3, e4, le_div_iff₀ (by positivity)]
      have h2t : t ^ 2 * (1 / t) = t := by field_simp
      calc (1 / Real.sin t ^ 2 + 1 / t * (Real.cos (3 * t / 2) / Real.sin (3 * t / 2))) * t ^ 2
          = t ^ 2 / Real.sin t ^ 2 + (t ^ 2 * (1 / t)) *
              (Real.cos (3 * t / 2) / Real.sin (3 * t / 2)) := by ring
        _ = _ := by rw [h2t]
        _ ≤ 5 / 3 := key
    have htot : 5 * (q : ℝ) ^ 2 / π ^ 2 + 5 * q ^ 2 / (3 * π ^ 2) = 20 / (3 * π ^ 2) * q ^ 2 := by
      field_simp; ring
    calc ∑ r ∈ Finset.Icc 1 L, F r + ∑ k ∈ Finset.Icc 1 K, F (q - k)
        ≤ C * (fq q 1 + ∑ r ∈ Finset.Icc 2 L, fq q r) +
            C * (fq q (1 / 2) + ∑ k ∈ Finset.Icc 2 K, fq q (k - 1 / 2)) :=
          add_le_add (hS1.trans hlowC) (hS2.trans hhighC)
      _ ≤ C * (5 * q ^ 2 / (3 * π ^ 2)) + C * (5 * q ^ 2 / π ^ 2) := by
          have e1 := mul_le_mul_of_nonneg_left
            (show fq q 1 + ∑ r ∈ Finset.Icc 2 L, fq q r ≤ 5 * q ^ 2 / (3 * π ^ 2) by linarith) hC
          have e2 := mul_le_mul_of_nonneg_left
            (show fq q (1 / 2) + ∑ k ∈ Finset.Icc 2 K, fq q (k - 1 / 2) ≤ 5 * q ^ 2 / π ^ 2 by
              linarith) hC
          linarith
      _ = C * (5 * q ^ 2 / π ^ 2 + 5 * q ^ 2 / (3 * π ^ 2)) := by ring
      _ = 20 / (3 * π ^ 2) * C * q ^ 2 := by rw [htot]; ring
  · -- Second bound.
    have hGA : ∀ u, G u ≤ A := fun u => min_le_left _ _
    have hG0 : ∀ u, 0 ≤ G u := fun u => le_min hA (mul_nonneg hC (fq_nonneg _ _))
    have hfam1 : ∑ r ∈ Finset.Icc 1 L, G r ≤ 2 * (q / π) * √(A * C) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      have := sum_G_le (u₁ := 1) (m := L) hq0 hA hC le_rfl (by linarith)
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [G]; push_cast; ring_nf
    have hfam2 : ∑ k ∈ Finset.Icc 1 K, G (k - 1 / 2) ≤ A + 2 * (q / π) * √(A * C) := by
      rcases Nat.lt_or_ge K 1 with hK | hK
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
      rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (by simp; omega : 1 ∈ Finset.Icc 1 K)]
      rw [show Finset.Icc 1 K \ {1} = Finset.Ico 2 (K + 1) by ext x; simp; omega,
        Finset.sum_Ico_eq_sum_range, show K + 1 - 2 = K - 1 by omega]
      refine add_le_add (hGA _) ?_
      have := sum_G_le (u₁ := 3 / 2) (m := K - 1) hq0 hA hC (by norm_num)
        (by rw [Nat.cast_sub hK]; push_cast; linarith)
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [G]; push_cast; ring_nf
    have h4 : 4 * (q : ℝ) / π * √(A * C) = 2 * (2 * (q / π) * √(A * C)) := by ring
    rw [h4]
    linarith


open Classical in
/-- **Reduction for Lemma 4.1.2.**  For `0 ≤ y₁ < n ≤ y₂ ≤ Q/2`, `q ∤ n`, `y₂ - y₁ ≤ q`, the terms
are bounded by `min(A, C f_q(R + τ_R))` over distinct residues `R ∈ [1, q-1]`, `τ_R ∈ [0, 1/2]`. -/
theorem residue_form₂ {α Q : ℝ} {a : ℤ} {q : ℕ} (h : Approx α a q Q) {y₁ y₂ : ℝ}
    (hy : 0 ≤ y₁) (hlen : y₂ - y₁ ≤ q) (hy₂ : y₂ ≤ Q / 2) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ τ : ℕ → ℝ, (∀ R, τ R ∈ Icc (0 : ℝ) (1 / 2)) ∧
      ∑ n ∈ Finset.Ioc ⌊y₁⌋ ⌊y₂⌋,
          (if (q : ℤ) ∣ n then 0 else min A (C / Real.sin (π * α * n) ^ 2)) ≤
        ∑ R ∈ Finset.Icc 1 (q - 1), min A (C * fq q (R + τ R)) := by
  obtain ⟨hq1, hcop, β, hβ, hα, hqQ⟩ := h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hQ0 : 0 < Q := by linarith
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq1
  set S := Finset.Ioc ⌊y₁⌋ ⌊y₂⌋
  set S' := S.filter fun n => ¬ (q : ℤ) ∣ n
  have hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ y₂ := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have h0 : 0 ≤ ⌊y₁⌋ := Int.floor_nonneg.2 hy
    exact ⟨by omega, (Int.cast_le.2 hn.2).trans (Int.floor_le y₂)⟩
  have hgap : ∀ n ∈ S, ∀ n' ∈ S, n - n' < q := by
    intro n hn n' hn'
    rw [Finset.mem_Ioc] at hn hn'
    have h1 : ((n - n' : ℤ) : ℝ) < q := by
      have a1 : (n : ℝ) ≤ y₂ := (Int.cast_le.2 hn.2).trans (Int.floor_le y₂)
      have a2 : y₁ < n' := by
        have := Int.lt_floor_add_one y₁
        have : ((⌊y₁⌋ : ℤ) : ℝ) + 1 ≤ n' := by exact_mod_cast hn'.1
        linarith
      push_cast; linarith
    exact_mod_cast h1
  -- Orientation.
  obtain ⟨σ, hσ, hσβ⟩ : ∃ σ : ℤ, σ * σ = 1 ∧ 0 ≤ (σ : ℝ) * β := by
    rcases le_or_gt 0 β with h0 | h0
    · exact ⟨1, by norm_num, by simpa using h0⟩
    · exact ⟨-1, by norm_num, by push_cast; linarith⟩
  have hσr : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
  have hσabs : |(σ : ℝ)| = 1 := by
    have : |(σ : ℝ)| * |(σ : ℝ)| = 1 := by rw [← abs_mul, hσr, abs_one]
    nlinarith [abs_nonneg (σ : ℝ)]
  set τ' := fun n : ℤ => (σ : ℝ) * β * n / Q
  have hτ' : ∀ n ∈ S, τ' n ∈ Icc (0 : ℝ) (1 / 2) := by
    intro n hn
    obtain ⟨h1, h2⟩ := hS n hn
    have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
    have hσβ1 : (σ : ℝ) * β ≤ 1 := by
      calc (σ : ℝ) * β ≤ |(σ : ℝ) * β| := le_abs_self _
        _ = |β| := by rw [abs_mul, hσabs, one_mul]
        _ ≤ 1 := hβ
    simp only [τ', mem_Icc]
    constructor
    · positivity
    · rw [div_le_iff₀ hQ0]; nlinarith
  set m := fun n : ℤ => σ * (a * n)
  set R := fun n : ℤ => (m n % (q : ℤ)).toNat
  have hRcast : ∀ n, ((R n : ℕ) : ℤ) = m n % q := fun n =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqz.ne')
  have hRlt : ∀ n, R n < q := by
    intro n; simp only [R]
    have h1 := Int.emod_nonneg (m n) hqz.ne'
    have h2 := Int.emod_lt_of_pos (m n) hqz
    omega
  have hRpos : ∀ n ∈ S', 1 ≤ R n := by
    intro n hn
    rw [Finset.mem_filter] at hn
    by_contra h0
    have h00 : m n % q = 0 := by have := hRcast n; omega
    apply hn.2
    have h1 : (q : ℤ) ∣ σ * (a * n) := Int.dvd_of_emod_eq_zero h00
    have h2 : (q : ℤ) ∣ σ * (σ * (a * n)) := dvd_mul_of_dvd_right h1 σ
    rw [← mul_assoc, hσ, one_mul] at h2
    exact hcop.symm.dvd_of_dvd_mul_left h2
  have hterm : ∀ n : ℤ, min A (C / Real.sin (π * α * n) ^ 2) = min A (C * fq q (R n + τ' n)) := by
    intro n
    congr 1
    rw [fq, mul_one_div]
    apply congrArg (fun x : ℝ => C / x)
    have hm : a * n = σ * (q * (m n / q) + (R n : ℤ)) := by
      rw [hRcast, Int.mul_ediv_add_emod]; simp only [m]; rw [← mul_assoc, hσ, one_mul]
    have harg : π * α * n = (σ : ℝ) * (π * ((R n : ℝ) + τ' n) / q + ((m n / q : ℤ) : ℝ) * π) := by
      have e : π * α * n = π * (((a * n : ℤ) : ℝ) + β * n / Q) / q := by
        rw [hα]; push_cast; field_simp
      rw [e, hm]; push_cast; simp only [τ']; field_simp; ring_nf
      rw [show (σ : ℝ) ^ 2 = 1 by rw [sq, hσr]]; ring
    rw [harg]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hσ with hs | hs <;>
    · subst hs; push_cast
      simp only [one_mul, neg_one_mul, Real.sin_neg, neg_sq]
      rw [sin_sq_add_int_mul_pi]
  have hinj : Set.InjOn R S' := by
    intro n hn n' hn' hR
    have hn1 := (Finset.mem_filter.1 hn).1
    have hn1' := (Finset.mem_filter.1 hn').1
    have hmod : m n % q = m n' % q := by rw [← hRcast, ← hRcast]; exact congrArg _ hR
    have hdvd : (q : ℤ) ∣ a * (n - n') := by
      have h1 : (q : ℤ) ∣ m n - m n' := Int.ModEq.dvd hmod.symm
      have : m n - m n' = σ * (a * (n - n')) := by simp only [m]; ring
      rw [this] at h1
      have h2 : (q : ℤ) ∣ σ * (σ * (a * (n - n'))) := dvd_mul_of_dvd_right h1 σ
      rwa [← mul_assoc, hσ, one_mul] at h2
    have hd : (q : ℤ) ∣ n - n' := hcop.symm.dvd_of_dvd_mul_left hdvd
    have g1 := hgap n hn1 n' hn1'
    have g2 := hgap n' hn1' n hn1
    obtain ⟨t, ht⟩ := hd
    have : t = 0 := by
      by_contra ht0
      rcases lt_or_gt_of_ne ht0 with h | h
      · have : (q : ℤ) * t ≤ -q := by nlinarith
        omega
      · have : (q : ℤ) ≤ q * t := by nlinarith
        omega
    subst this; omega
  set τR := fun r : ℕ => if hr : ∃ n ∈ S', R n = r then τ' hr.choose else 0
  have hτR : ∀ n ∈ S', τR (R n) = τ' n := by
    intro n hn
    have hex : ∃ n' ∈ S', R n' = R n := ⟨n, hn, rfl⟩
    simp only [τR, dif_pos hex]
    have := hex.choose_spec
    rw [hinj this.1 hn this.2]
  refine ⟨τR, fun r => ?_, ?_⟩
  · simp only [τR]
    split_ifs with hr
    · exact hτ' _ (Finset.mem_filter.1 hr.choose_spec.1).1
    · exact ⟨le_rfl, by norm_num⟩
  · set g := fun r : ℕ => min A (C * fq q (r + τR r))
    have hg0 : ∀ r, 0 ≤ g r := fun r => le_min hA (mul_nonneg hC (fq_nonneg _ _))
    rw [← Finset.sum_filter_not_add_sum_filter S (fun n => (q : ℤ) ∣ n)]
    have hzero : ∑ n ∈ S.filter (fun n => (q : ℤ) ∣ n),
        (if (q : ℤ) ∣ n then 0 else min A (C / Real.sin (π * α * n) ^ 2)) = 0 :=
      Finset.sum_eq_zero fun n hn => by rw [if_pos (Finset.mem_filter.1 hn).2]
    rw [hzero, add_zero]
    have hS'eq : ∑ n ∈ S', (if (q : ℤ) ∣ n then 0 else min A (C / Real.sin (π * α * n) ^ 2)) =
        ∑ n ∈ S', g (R n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [if_neg (Finset.mem_filter.1 hn).2, hterm n]
      simp only [g, hτR n hn]
    rw [hS'eq, ← Finset.sum_image (fun n hn n' hn' h => hinj hn hn' h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => hg0 r
    intro r hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hr
    simp only [Finset.mem_Icc]
    exact ⟨hRpos n hn, by have := hRlt n; omega⟩

/-- **[H, Lemma 4.1.2]** -/
theorem lemma_4_1_2 {α Q : ℝ} {a : ℤ} {q : ℕ} (h : Approx α a q Q) {y₁ y₂ : ℝ}
    (hy : 0 ≤ y₁) (_hy₁₂ : y₁ < y₂) (hlen : y₂ - y₁ ≤ q) (hy₂ : y₂ ≤ Q / 2) {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∑ n ∈ Finset.Ioc ⌊y₁⌋ ⌊y₂⌋,
        (if (q : ℤ) ∣ n then 0 else min A (C / Real.sin (π * α * n) ^ 2)) ≤
      min (20 / (3 * π ^ 2) * C * q ^ 2) (2 * A + 4 * q / π * √(A * C)) := by
  obtain ⟨τ, hτ, hle⟩ := residue_form₂ h hy hlen hy₂ hA hC
  exact hle.trans (core_4_1_2 h.1 hA hC τ hτ)


/-! ## Lemma 4.1.3 -/

open Classical in
/-- **Reduction for Lemmas 4.1.2–4.1.3**, for any nonnegative summand `Φ(sin²(παn))`.  For `0 ≤ y₁ < n ≤ y₂ ≤ Q/2`, `q ∤ n`, `y₂ - y₁ ≤ q`, the terms
are bounded by `Φ(sin²(π(R + τ_R)/q))` over distinct residues `R ∈ [1, q-1]`, `τ_R ∈ [0, 1/2]`. -/
theorem residue_form_gen {α Q : ℝ} {a : ℤ} {q : ℕ} (h : Approx α a q Q) {y₁ y₂ : ℝ}
    (hy : 0 ≤ y₁) (hlen : y₂ - y₁ ≤ q) (hy₂ : y₂ ≤ Q / 2) (Φ : ℝ → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) :
    ∃ τ : ℕ → ℝ, (∀ R, τ R ∈ Icc (0 : ℝ) (1 / 2)) ∧
      ∑ n ∈ Finset.Ioc ⌊y₁⌋ ⌊y₂⌋,
          (if (q : ℤ) ∣ n then 0 else Φ (Real.sin (π * α * n) ^ 2)) ≤
        ∑ R ∈ Finset.Icc 1 (q - 1), Φ (Real.sin (π * (R + τ R) / q) ^ 2) := by
  obtain ⟨hq1, hcop, β, hβ, hα, hqQ⟩ := h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hQ0 : 0 < Q := by linarith
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq1
  set S := Finset.Ioc ⌊y₁⌋ ⌊y₂⌋
  set S' := S.filter fun n => ¬ (q : ℤ) ∣ n
  have hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ y₂ := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have h0 : 0 ≤ ⌊y₁⌋ := Int.floor_nonneg.2 hy
    exact ⟨by omega, (Int.cast_le.2 hn.2).trans (Int.floor_le y₂)⟩
  have hgap : ∀ n ∈ S, ∀ n' ∈ S, n - n' < q := by
    intro n hn n' hn'
    rw [Finset.mem_Ioc] at hn hn'
    have h1 : ((n - n' : ℤ) : ℝ) < q := by
      have a1 : (n : ℝ) ≤ y₂ := (Int.cast_le.2 hn.2).trans (Int.floor_le y₂)
      have a2 : y₁ < n' := by
        have := Int.lt_floor_add_one y₁
        have : ((⌊y₁⌋ : ℤ) : ℝ) + 1 ≤ n' := by exact_mod_cast hn'.1
        linarith
      push_cast; linarith
    exact_mod_cast h1
  -- Orientation.
  obtain ⟨σ, hσ, hσβ⟩ : ∃ σ : ℤ, σ * σ = 1 ∧ 0 ≤ (σ : ℝ) * β := by
    rcases le_or_gt 0 β with h0 | h0
    · exact ⟨1, by norm_num, by simpa using h0⟩
    · exact ⟨-1, by norm_num, by push_cast; linarith⟩
  have hσr : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
  have hσabs : |(σ : ℝ)| = 1 := by
    have : |(σ : ℝ)| * |(σ : ℝ)| = 1 := by rw [← abs_mul, hσr, abs_one]
    nlinarith [abs_nonneg (σ : ℝ)]
  set τ' := fun n : ℤ => (σ : ℝ) * β * n / Q
  have hτ' : ∀ n ∈ S, τ' n ∈ Icc (0 : ℝ) (1 / 2) := by
    intro n hn
    obtain ⟨h1, h2⟩ := hS n hn
    have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
    have hσβ1 : (σ : ℝ) * β ≤ 1 := by
      calc (σ : ℝ) * β ≤ |(σ : ℝ) * β| := le_abs_self _
        _ = |β| := by rw [abs_mul, hσabs, one_mul]
        _ ≤ 1 := hβ
    simp only [τ', mem_Icc]
    constructor
    · positivity
    · rw [div_le_iff₀ hQ0]; nlinarith
  set m := fun n : ℤ => σ * (a * n)
  set R := fun n : ℤ => (m n % (q : ℤ)).toNat
  have hRcast : ∀ n, ((R n : ℕ) : ℤ) = m n % q := fun n =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqz.ne')
  have hRlt : ∀ n, R n < q := by
    intro n; simp only [R]
    have h1 := Int.emod_nonneg (m n) hqz.ne'
    have h2 := Int.emod_lt_of_pos (m n) hqz
    omega
  have hRpos : ∀ n ∈ S', 1 ≤ R n := by
    intro n hn
    rw [Finset.mem_filter] at hn
    by_contra h0
    have h00 : m n % q = 0 := by have := hRcast n; omega
    apply hn.2
    have h1 : (q : ℤ) ∣ σ * (a * n) := Int.dvd_of_emod_eq_zero h00
    have h2 : (q : ℤ) ∣ σ * (σ * (a * n)) := dvd_mul_of_dvd_right h1 σ
    rw [← mul_assoc, hσ, one_mul] at h2
    exact hcop.symm.dvd_of_dvd_mul_left h2
  have hterm : ∀ n : ℤ, Φ (Real.sin (π * α * n) ^ 2) = Φ (Real.sin (π * (R n + τ' n) / q) ^ 2) := by
    intro n
    apply congrArg Φ
    have hm : a * n = σ * (q * (m n / q) + (R n : ℤ)) := by
      rw [hRcast, Int.mul_ediv_add_emod]; simp only [m]; rw [← mul_assoc, hσ, one_mul]
    have harg : π * α * n = (σ : ℝ) * (π * ((R n : ℝ) + τ' n) / q + ((m n / q : ℤ) : ℝ) * π) := by
      have e : π * α * n = π * (((a * n : ℤ) : ℝ) + β * n / Q) / q := by
        rw [hα]; push_cast; field_simp
      rw [e, hm]; push_cast; simp only [τ']; field_simp; ring_nf
      rw [show (σ : ℝ) ^ 2 = 1 by rw [sq, hσr]]; ring
    rw [harg]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hσ with hs | hs <;>
    · subst hs; push_cast
      simp only [one_mul, neg_one_mul, Real.sin_neg, neg_sq]
      rw [sin_sq_add_int_mul_pi]
  have hinj : Set.InjOn R S' := by
    intro n hn n' hn' hR
    have hn1 := (Finset.mem_filter.1 hn).1
    have hn1' := (Finset.mem_filter.1 hn').1
    have hmod : m n % q = m n' % q := by rw [← hRcast, ← hRcast]; exact congrArg _ hR
    have hdvd : (q : ℤ) ∣ a * (n - n') := by
      have h1 : (q : ℤ) ∣ m n - m n' := Int.ModEq.dvd hmod.symm
      have : m n - m n' = σ * (a * (n - n')) := by simp only [m]; ring
      rw [this] at h1
      have h2 : (q : ℤ) ∣ σ * (σ * (a * (n - n'))) := dvd_mul_of_dvd_right h1 σ
      rwa [← mul_assoc, hσ, one_mul] at h2
    have hd : (q : ℤ) ∣ n - n' := hcop.symm.dvd_of_dvd_mul_left hdvd
    have g1 := hgap n hn1 n' hn1'
    have g2 := hgap n' hn1' n hn1
    obtain ⟨t, ht⟩ := hd
    have : t = 0 := by
      by_contra ht0
      rcases lt_or_gt_of_ne ht0 with h | h
      · have : (q : ℤ) * t ≤ -q := by nlinarith
        omega
      · have : (q : ℤ) ≤ q * t := by nlinarith
        omega
    subst this; omega
  set τR := fun r : ℕ => if hr : ∃ n ∈ S', R n = r then τ' hr.choose else 0
  have hτR : ∀ n ∈ S', τR (R n) = τ' n := by
    intro n hn
    have hex : ∃ n' ∈ S', R n' = R n := ⟨n, hn, rfl⟩
    simp only [τR, dif_pos hex]
    have := hex.choose_spec
    rw [hinj this.1 hn this.2]
  refine ⟨τR, fun r => ?_, ?_⟩
  · simp only [τR]
    split_ifs with hr
    · exact hτ' _ (Finset.mem_filter.1 hr.choose_spec.1).1
    · exact ⟨le_rfl, by norm_num⟩
  · set g := fun r : ℕ => Φ (Real.sin (π * (r + τR r) / q) ^ 2)
    have hg0 : ∀ r, 0 ≤ g r := fun r => hΦ _
    rw [← Finset.sum_filter_not_add_sum_filter S (fun n => (q : ℤ) ∣ n)]
    have hzero : ∑ n ∈ S.filter (fun n => (q : ℤ) ∣ n),
        (if (q : ℤ) ∣ n then 0 else Φ (Real.sin (π * α * n) ^ 2)) = 0 :=
      Finset.sum_eq_zero fun n hn => by rw [if_pos (Finset.mem_filter.1 hn).2]
    rw [hzero, add_zero]
    have hS'eq : ∑ n ∈ S', (if (q : ℤ) ∣ n then 0 else Φ (Real.sin (π * α * n) ^ 2)) =
        ∑ n ∈ S', g (R n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [if_neg (Finset.mem_filter.1 hn).2, hterm n]
      simp only [g, hτR n hn]
    rw [hS'eq, ← Finset.sum_image (fun n hn n' hn' h => hinj hn hn' h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => hg0 r
    intro r hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hr
    simp only [Finset.mem_Icc]
    exact ⟨hRpos n hn, by have := hRlt n; omega⟩


end TernaryGoldbach.MinorArcs


