-- Prove2me | Definitions.hex_bf.hex_8d.Def_RNotes_P2M_PartI_entry_13_6_1_product_euler_r3
-- name    : RNotes_P2M_PartI_entry_13_6_1_product_euler_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:02:19.050689+00:00
-- url     : https://prove2.me/theorems/bf8d4b40-3f53-5dac-b5b4-51772cec1fe9
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_13_6_1_product_euler
-- statement:
--   Support module `RNotes.P2M.PartI.entry_13_6_1_product_euler` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 45 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_13_6_1_product_euler of the rnote repository at 4d5ddaa8.

import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_48.hex_8f.Def_RNotes_P2M_PartI_theorem_13_5_1_analytic_r3
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Part B of `entry_13_6_1_product`: the Euler series `F_n`, the function `H`, the
rescaled map `S`, and the collapse of `H(q^N, ·)` to `ch13KInf`.
-/
namespace RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology

noncomputable section

/-- `T(n,r) = n²+n+r(n+1)+r(r-1)/2 = C(n+r+1,2)+C(n+1,2) ≥ 0`, the exponent in
`ch13FormalTerm`. -/
def e1361Exp (n : ℤ) (r : ℕ) : ℕ :=
  (n*n + n + (r:ℤ)*(n+1) + ((r*(r-1)/2 : ℕ) : ℤ)).toNat

/-- The integer exponent (before `toNat`). -/
def e1361ExpZ (n : ℤ) (r : ℕ) : ℤ :=
  n*n + n + (r:ℤ)*(n+1) + ((r*(r-1)/2 : ℕ) : ℤ)

/-- The `r`-th coefficient of the Euler series `F_n`. -/
def e1361f (q : ℂ) (n : ℤ) (r : ℕ) : ℂ :=
  (-1:ℂ)^r * q^(e1361Exp n r) / qPoch q q r

/-- The Euler series `F_n(z) = Σ_r (-1)^r q^{T(n,r)} z^r/(q;q)_r`. -/
def e1361F (q : ℂ) (n : ℤ) (z : ℂ) : ℂ :=
  ∑' r : ℕ, e1361f q n r * z^r

/-- `g_m(z) = ∏_{l<m} (q^{2l} - z q^l)`. -/
def e1361g (q z : ℂ) (m : ℕ) : ℂ :=
  ∏ l ∈ Finset.range m, (q^(2*l) - z * q^l)

/-- `H(z,w) = Σ_{n≥0} (-1)^n q^{n²+n} w^n/(zq;q)_n + Σ_{m≥1} (-1)^m g_m(z) w^{-m}`. -/
def e1361H (q z w : ℂ) : ℂ :=
  (∑' n : ℕ, (-1:ℂ)^n * q^(n*n+n) * w^n / qPoch (z*q) q n) +
  ∑' m : ℕ, (-1:ℂ)^(m+1) * e1361g q z (m+1) / w^(m+1)

/-- `ρ_l(z) = q^l (q^l - z)/(1 - z)`. -/
def e1361rho (q z : ℂ) (l : ℕ) : ℂ := q^l * (q^l - z) / (1 - z)

/-- `a_n(z,u) = (-1)^n q^{n²+n} (1-z)^n u^{n+1}/(zq;q)_n`. -/
def e1361a (q z u : ℂ) (n : ℕ) : ℂ :=
  (-1:ℂ)^n * q^(n*n+n) * (1-z)^n * u^(n+1) / qPoch (z*q) q n

/-- `b_m(z,u) = (-1)^m ∏_{1≤l<m} ρ_l(z) / u^{m-1}`. -/
def e1361b (q z u : ℂ) (m : ℕ) : ℂ :=
  (-1:ℂ)^m * (∏ l ∈ Finset.Ico 1 m, e1361rho q z l) / u^(m-1)

/-- `S(z,u) = Σ_{n≥1} a_n(z,u) + Σ_{m≥2} b_m(z,u)`. -/
def e1361S (q z u : ℂ) : ℂ :=
  (∑' n : ℕ, e1361a q z u (n+1)) + ∑' m : ℕ, e1361b q z u (m+2)

-- B1a: the integer exponent identities.

/-- B1a(i): `T(n,r) ≥ 0` as an integer. -/
lemma e1361Exp_nonneg (n : ℤ) (r : ℕ) :
    0 ≤ n*n + n + (r:ℤ)*(n+1) + ((r*(r-1)/2 : ℕ) : ℤ) := by
  have hdiv : 2 ∣ r*(r-1) := by
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self r
    exact ⟨k, by omega⟩
  have hr : (2:ℤ) * ((r*(r-1)/2 : ℕ) : ℤ) = (r:ℤ)*((r:ℤ)-1) := by
    have h : 2 * (r*(r-1)/2) = r*(r-1) := Nat.mul_div_cancel' hdiv
    rcases r with _ | r
    · simp
    · have h' : ((2 * ((r+1)*(r+1-1)/2) : ℕ) : ℤ) = (((r+1)*(r+1-1) : ℕ) : ℤ) := by
        rw [h]
      rw [Nat.add_sub_cancel] at h' ⊢
      rw [Nat.cast_mul, Nat.cast_ofNat] at h'
      rw [h']
      push_cast
      ring
  have hx : ∀ x : ℤ, 0 ≤ x*(x+1) := by
    intro x
    rcases le_or_gt 0 x with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  nlinarith [hx (n + (r:ℤ)), hx n, hr]

/-- The integer value of `e1361Exp`. -/
lemma e1361Exp_cast (n : ℤ) (r : ℕ) :
    (e1361Exp n r : ℤ) = n*n + n + (r:ℤ)*(n+1) + ((r*(r-1)/2 : ℕ) : ℤ) := by
  unfold e1361Exp
  exact Int.toNat_of_nonneg (e1361Exp_nonneg n r)

/-- `(r+1)r/2 = r(r-1)/2 + r`. -/
lemma e1361_tri_succ (r : ℕ) : (r+1)*r/2 = r*(r-1)/2 + r := by
  have h1 : Nat.choose (r+1) 2 = (r+1)*r/2 := by
    rw [Nat.choose_two_right]; simp
  have h2 : Nat.choose r 2 = r*(r-1)/2 := Nat.choose_two_right r
  rw [← h1, ← h2, Nat.choose_succ_succ' r 1, Nat.choose_one_right]
  simp
  omega

/-- The one-step exponent identity as an integer equality. -/
lemma e1361Exp_succ_int (n : ℤ) (r : ℕ) :
    (e1361Exp n (r+1) : ℤ) = (e1361Exp n r : ℤ) + (n + r + 1) := by
  have hsub : (r+1)-1 = r := by omega
  have htri : (((r+1)*((r+1)-1)/2 : ℕ) : ℤ) = ((r*(r-1)/2 : ℕ) : ℤ) + r := by
    rw [hsub, e1361_tri_succ]
    push_cast
    ring
  rw [e1361Exp_cast, e1361Exp_cast, htri]
  push_cast
  ring

/-- One-step rule for `e1361Exp`, valid once `r ≥ n.natAbs` (so that `n+r+1 ≥ 0`). -/
lemma e1361Exp_succ_large (n : ℤ) (r : ℕ) (hr : n.natAbs ≤ r) :
    e1361Exp n (r+1) = e1361Exp n r + (n + r + 1).toNat := by
  have hnr : (0:ℤ) ≤ n + r + 1 := by
    have h1 : (-(n.natAbs : ℤ)) ≤ n := by omega
    have h2 : (n.natAbs : ℤ) ≤ r := by exact_mod_cast hr
    omega
  have h := e1361Exp_succ_int n r
  rw [← Int.toNat_of_nonneg hnr] at h
  exact_mod_cast h

/-- B1a(ii): `T(n+1,r) = T(n,r) + 2n+2+r` for `n ≥ 0`. -/
lemma e1361Exp_step1_nat (n : ℕ) (r : ℕ) :
    e1361Exp ((n:ℤ)+1) r = e1361Exp (n:ℤ) r + (2*n+2+r) := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [e1361Exp_cast, e1361Exp_cast]
  ring

/-- B1a(iii): `T(n+1,r) + n + 1 = T(n,r+1) + 2n + 2` for `n ≥ 0`. -/
lemma e1361Exp_step2_nat (n : ℕ) (r : ℕ) :
    e1361Exp ((n:ℤ)+1) r + (n+1) = e1361Exp (n:ℤ) (r+1) + (2*n+2) := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [e1361Exp_cast, e1361Exp_cast]
  simp only [Nat.succ_sub_one]
  rw [e1361_tri_succ]
  push_cast
  ring

/-- `T(n+1,r+1) = T(n+1,r) + (n+r+2)`. -/
lemma e1361Exp_succ (n : ℕ) (r : ℕ) :
    e1361Exp ((n:ℤ)+1) (r+1) = e1361Exp ((n:ℤ)+1) r + (n+r+2) := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [e1361Exp_cast, e1361Exp_cast]
  simp only [Nat.succ_sub_one]
  rw [e1361_tri_succ]
  push_cast
  ring

/-- The exponent identity for the negative-index recurrence. -/
lemma e1361Exp_step_neg (m r : ℕ) :
    e1361Exp (-(m:ℤ)-1) (r+1) = e1361Exp (-(m:ℤ)) r + m := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [e1361Exp_cast, e1361Exp_cast]
  simp only [Nat.succ_sub_one]
  rw [e1361_tri_succ]
  push_cast
  ring

/-- The other exponent identity for the negative-index recurrence. -/
lemma e1361Exp_step_neg2 (m r : ℕ) :
    e1361Exp (-(m:ℤ)) (r+1) + m = e1361Exp (-(m:ℤ)) r + (r+1) := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [e1361Exp_cast, e1361Exp_cast]
  cases r with
  | zero =>
    norm_num
    ring
  | succ r =>
    simp only [Nat.succ_sub_one]
    rw [e1361_tri_succ]
    push_cast
    ring

-- The recurrence of the coefficients.

/-- `(q;q)_{r+1} = (q;q)_r * (1-q^{r+1})`. -/
lemma qPoch_succ (q : ℂ) (r : ℕ) :
    qPoch q q (r+1) = qPoch q q r * (1 - q^(r+1)) := by
  unfold qPoch
  rw [Finset.prod_range_succ]
  congr 1
  ring

lemma qPoch_succ_gen (a q : ℂ) (r : ℕ) :
    qPoch a q (r+1) = qPoch a q r * (1 - a*q^r) := by
  unfold qPoch
  rw [Finset.prod_range_succ]

lemma e1361_one_sub_pow_ne (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) : 1 - q^(r+1) ≠ 0 := by
  intro h
  have h2 : ‖q^(r+1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero r)
  rw [← sub_eq_zero.mp h, norm_one] at h2
  exact lt_irrefl _ h2

lemma e1361_div_aux {a b c d e P D : ℂ} (hP : P ≠ 0) (hD : D ≠ 0)
    (h : a*b - c*d*D = e) : a*(b/(P*D)) - c*(d/P) = e/(P*D) := by
  have hPD : P*D ≠ 0 := mul_ne_zero hP hD
  rw [eq_div_iff hPD, sub_mul, mul_assoc a, div_mul_cancel₀ b hPD,
    ← mul_assoc (c*(d/P)) P D, mul_assoc c (d/P) P, div_mul_cancel₀ d hP]
  exact h

lemma e1361_div_aux' {a b c d e P D : ℂ} (hP : P ≠ 0) (hD : D ≠ 0)
    (h : b - c*d*D = a*e) : b/(P*D) - c*(d/P) = a*(e/(P*D)) := by
  have hPD : P*D ≠ 0 := mul_ne_zero hP hD
  rw [← mul_div_assoc a e (P*D), eq_div_iff hPD, sub_mul, div_mul_cancel₀ b hPD,
    ← mul_assoc (c*(d/P)) P D, mul_assoc c (d/P) P, div_mul_cancel₀ d hP]
  exact h

/-- The coefficient recurrence `f(n+1,r+1) - q^{n+1} f(n+1,r) = q^{2n+2} f(n,r+1)`. -/
lemma e1361f_rec (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (r : ℕ) :
    e1361f q ((n:ℤ)+1) (r+1) - q^(n+1) * e1361f q ((n:ℤ)+1) r =
      q^(2*n+2) * e1361f q (n:ℤ) (r+1) := by
  have hqr0 : qPoch q q r ≠ 0 := qPoch_self_ne q hq r
  have h1mq : 1 - q^(r+1) ≠ 0 := e1361_one_sub_pow_ne q hq r
  have hE2 : e1361Exp ((n:ℤ)+1) r = e1361Exp (n:ℤ) (r+1) + (n+1) := by
    have h := e1361Exp_step2_nat n r; omega
  have hE1 : e1361Exp ((n:ℤ)+1) (r+1) = e1361Exp (n:ℤ) (r+1) + (2*n+2) + (r+1) := by
    have h := e1361Exp_succ n r; omega
  unfold e1361f
  rw [qPoch_succ, hE1, hE2]
  apply e1361_div_aux' hqr0 h1mq
  simp only [pow_add]
  ring

/-- The coefficient recurrence at negative index:
`q^{2m} f(-m,r+1) - q^m f(-m,r) = f(-m-1,r+1)`. -/
lemma e1361f_rec_neg (q : ℂ) (hq : ‖q‖ < 1) (m r : ℕ) :
    q^(2*m) * e1361f q (-(m:ℤ)) (r+1) - q^m * e1361f q (-(m:ℤ)) r =
      e1361f q (-(m:ℤ)-1) (r+1) := by
  have hqr0 : qPoch q q r ≠ 0 := qPoch_self_ne q hq r
  have h1mq : 1 - q^(r+1) ≠ 0 := e1361_one_sub_pow_ne q hq r
  have hT1 : e1361Exp (-(m:ℤ)) (r+1) + m = e1361Exp (-(m:ℤ)) r + (r+1) :=
    e1361Exp_step_neg2 m r
  have hT2 : e1361Exp (-(m:ℤ)-1) (r+1) = e1361Exp (-(m:ℤ)) r + m :=
    e1361Exp_step_neg m r
  have hA : q^(2*m) * q^(e1361Exp (-(m:ℤ)) (r+1))
      = q^m * q^(e1361Exp (-(m:ℤ)) r) * q^(r+1) := by
    have h : 2*m + e1361Exp (-(m:ℤ)) (r+1) = m + e1361Exp (-(m:ℤ)) r + (r+1) := by
      omega
    rw [← pow_add, ← pow_add, ← pow_add, h]
  unfold e1361f
  rw [qPoch_succ, hT2]
  apply e1361_div_aux hqr0 h1mq
  linear_combination (-1:ℂ)^(r+1) * hA

/-- Monotonicity of `e1361Exp` at large `r`. -/
lemma e1361Exp_mono_large (n : ℤ) :
    ∀ {r s : ℕ}, n.natAbs ≤ r → r ≤ s → e1361Exp n r ≤ e1361Exp n s := by
  intro r s hr hrs
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s hrs ih =>
      have hsr : n.natAbs ≤ s := le_trans hr hrs
      have hstep := e1361Exp_succ_large n s hsr
      have hpos : 0 < (n + s + 1).toNat := by
        have h1 : (-(n.natAbs : ℤ)) ≤ n := by omega
        have h2 : (n.natAbs : ℤ) ≤ s := by exact_mod_cast hsr
        have hnn : (0:ℤ) < n + s + 1 := by omega
        rw [← Int.ofNat_lt, Int.toNat_of_nonneg hnn.le]
        exact_mod_cast hnn
      omega

-- B1b: summability of the Euler series.

/-- B1b: `F_n(z)` is summable for every `n : ℤ`, `z : ℂ`. -/
theorem e1361F_summable (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℤ) (z : ℂ) :
    Summable (fun r : ℕ => ‖e1361f Q n r * z^r‖) := by
  have hsum : Summable (fun r : ℕ => e1361f Q n r * z^r) := by
    by_cases hz : z = 0
    · subst hz
      apply summable_of_ne_finset_zero (s := {0})
      intro r hr
      have hr0 : r ≠ 0 := by simpa using hr
      simp [hr0]
    by_cases hQ0 : Q = 0
    · subst hQ0
      apply summable_of_ne_finset_zero (s := Finset.range (n.natAbs + 1))
      intro r hr
      have hrgt : n.natAbs < r := by simpa using hr
      have hE : e1361Exp n r ≠ 0 := by
        have hbase : 0 < e1361Exp n (n.natAbs + 1) := by
          have hstep := e1361Exp_succ_large n n.natAbs (le_refl _)
          have h1 : (-(n.natAbs : ℤ)) ≤ n := by omega
          have hnn : (0:ℤ) < n + (n.natAbs : ℤ) + 1 := by omega
          have hpos : 0 < (n + (n.natAbs : ℤ) + 1).toNat := by
            rw [← Int.ofNat_lt, Int.toNat_of_nonneg hnn.le]
            exact_mod_cast hnn
          omega
        have hmono := e1361Exp_mono_large n (r := n.natAbs + 1) (s := r) (by omega) (by omega)
        omega
      unfold e1361f
      simp [hE]
    -- main case: Q ≠ 0, z ≠ 0
    have hQnn : 0 ≤ ‖Q‖ := norm_nonneg _
    have hQpos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
    have hQpow : Tendsto (fun k : ℕ => ‖Q‖^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hQnn hQ
    have hto : Tendsto (fun r : ℕ => (n + r + 1).toNat) atTop atTop := by
      refine tendsto_atTop_atTop.2 (fun b => ⟨b + (-n).toNat, ?_⟩)
      intro r hr
      have hK : ((-n).toNat : ℤ) ≥ -n := by
        by_cases h : (0:ℤ) ≤ -n
        · rw [Int.toNat_of_nonneg h]
        · rw [Int.toNat_of_nonpos (le_of_not_ge h)]; omega
      have h2 : (b : ℤ) + ((-n).toNat : ℤ) ≤ r := by exact_mod_cast hr
      have hnn : (0:ℤ) ≤ n + r + 1 := by omega
      have hcast : ((n + r + 1).toNat : ℤ) = n + r + 1 := Int.toNat_of_nonneg hnn
      omega
    have hQpow' : Tendsto (fun r : ℕ => ‖Q‖^((n + r + 1).toNat)) atTop (𝓝 0) :=
      hQpow.comp hto
    have hQshift : Tendsto (fun r : ℕ => Q^(r+1)) atTop (𝓝 0) := by
      have h : Tendsto (fun r : ℕ => Q^r) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
      simpa [pow_succ] using h.mul tendsto_const_nhds
    have hden : Tendsto (fun r : ℕ => ‖1 - Q^(r+1)‖) atTop (𝓝 1) := by
      have h1 : Tendsto (fun r : ℕ => 1 - Q^(r+1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hQshift
      simpa using h1.norm
    have hlim_expr : Tendsto
        (fun r : ℕ => ‖Q‖^((n + r + 1).toNat) * ‖z‖ / ‖1 - Q^(r+1)‖) atTop (𝓝 0) := by
      have h := (hQpow'.mul_const ‖z‖).div hden (by norm_num : (1:ℝ) ≠ 0)
      convert h using 1
      · ext r; rfl
      · ring
    have hnorm : ∀ r : ℕ, ‖e1361f Q n r * z^r‖
        = ‖Q‖^(e1361Exp n r) * ‖z‖^r / ‖qPoch Q Q r‖ := by
      intro r
      unfold e1361f
      simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      ring
    have hratio_eq : ∀ᶠ r : ℕ in atTop,
        ‖Q‖^((n + r + 1).toNat) * ‖z‖ / ‖1 - Q^(r+1)‖
          = ‖e1361f Q n (r+1) * z^(r+1)‖ / ‖e1361f Q n r * z^r‖ := by
      filter_upwards [eventually_ge_atTop n.natAbs] with r hr
      rw [hnorm (r+1), hnorm r]
      have hE := e1361Exp_succ_large n r hr
      have hP : ‖qPoch Q Q r‖ ≠ 0 := norm_ne_zero_iff.mpr (qPoch_self_ne Q hQ r)
      have hQe : ‖Q‖^(e1361Exp n r) ≠ 0 := pow_ne_zero _ hQpos.ne'
      have hzr : ‖z‖^r ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
      have hZ : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have h1mq : ‖1 - Q^(r+1)‖ ≠ 0 := norm_ne_zero_iff.mpr (e1361_one_sub_pow_ne Q hQ r)
      rw [hE, pow_add ‖Q‖ (e1361Exp n r) ((n + (r:ℤ) + 1).toNat),
        qPoch_succ Q r, norm_mul (qPoch Q Q r) (1 - Q^(r+1)), pow_succ ‖z‖ r]
      generalize ‖Q‖ ^ (n + (r:ℤ) + 1).toNat = A
      generalize ‖1 - Q^(r+1)‖ = D at h1mq ⊢
      generalize ‖qPoch Q Q r‖ = P at hP ⊢
      generalize ‖Q‖ ^ e1361Exp n r = B at hQe ⊢
      generalize ‖z‖ ^ r = W at hzr ⊢
      generalize ‖z‖ = Z at hZ ⊢
      field_simp
      <;> ring
    have hfne : ∀ᶠ r : ℕ in atTop, e1361f Q n r * z^r ≠ 0 := by
      filter_upwards with r
      apply mul_ne_zero
      · unfold e1361f
        exact div_ne_zero
          (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0)) (pow_ne_zero _ hQ0))
          (qPoch_self_ne Q hQ r)
      · exact pow_ne_zero _ hz
    exact summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one hfne
      (hlim_expr.congr' hratio_eq)
  exact hsum.norm

-- B1c: the step identity for `n ≥ 0`.

/-- B1c: `Q^{2n+2} F_n(z) = (1 - z Q^{n+1}) F_{n+1}(z)`. -/
theorem e1361F_step_nat (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) (z : ℂ) :
    Q^(2*n+2) * e1361F Q (n:ℤ) z = (1 - z*Q^(n+1)) * e1361F Q ((n:ℤ)+1) z := by
  have hA : Summable (fun r : ℕ => e1361f Q (n:ℤ) r * z^r) :=
    (e1361F_summable Q hQ (n:ℤ) z).of_norm
  have hB : Summable (fun r : ℕ => e1361f Q ((n:ℤ)+1) r * z^r) :=
    (e1361F_summable Q hQ ((n:ℤ)+1) z).of_norm
  have hB1 : Summable (fun r : ℕ => e1361f Q ((n:ℤ)+1) (r+1) * z^(r+1)) :=
    (summable_nat_add_iff (f := fun r : ℕ => e1361f Q ((n:ℤ)+1) r * z^r) 1).mpr hB
  -- the r = 0 coefficients, via the existing exponent lemma
  have hb0 : e1361f Q ((n:ℤ)+1) 0 = Q^(2*n+2) * e1361f Q (n:ℤ) 0 := by
    unfold e1361f
    rw [e1361Exp_step1_nat n 0]
    simp [qPoch, pow_add]
    ring
  -- termwise recurrence
  have hrec : ∀ r : ℕ,
      e1361f Q ((n:ℤ)+1) (r+1) * z^(r+1) - z*Q^(n+1) * (e1361f Q ((n:ℤ)+1) r * z^r)
        = Q^(2*n+2) * (e1361f Q (n:ℤ) (r+1) * z^(r+1)) := by
    intro r
    have h := e1361f_rec Q hQ n r
    linear_combination z^(r+1) * h
  -- summed recurrence (HasSum, no rewriting under tsum)
  have hT : (∑' r : ℕ, e1361f Q ((n:ℤ)+1) (r+1) * z^(r+1))
        - z*Q^(n+1) * (∑' r : ℕ, e1361f Q ((n:ℤ)+1) r * z^r)
      = Q^(2*n+2) * ∑' r : ℕ, e1361f Q (n:ℤ) (r+1) * z^(r+1) := by
    have h := hB1.hasSum.sub (hB.hasSum.mul_left (z*Q^(n+1)))
    rw [show (fun r : ℕ => e1361f Q ((n:ℤ)+1) (r+1) * z^(r+1)
              - z*Q^(n+1) * (e1361f Q ((n:ℤ)+1) r * z^r))
          = (fun r : ℕ => Q^(2*n+2) * (e1361f Q (n:ℤ) (r+1) * z^(r+1)))
        from funext hrec] at h
    exact h.tsum_eq.symm.trans tsum_mul_left
  -- peel off r = 0 on both series
  have hS0 := hA.tsum_eq_zero_add
  have hS1 := hB.tsum_eq_zero_add
  unfold e1361F
  linear_combination Q^(2*n+2) * hS0 - hS1 - hT - hb0

-- B1d: the step identity for `n < 0`.

/-- B1d: `F_{-m-1}(z) = (Q^{2m} - z Q^m) F_{-m}(z)`. -/
theorem e1361F_step_neg (Q : ℂ) (hQ : ‖Q‖ < 1) (m : ℕ) (z : ℂ) :
    e1361F Q (-(m:ℤ)-1) z = (Q^(2*m) - z*Q^m) * e1361F Q (-(m:ℤ)) z := by
  have hA : Summable (fun r : ℕ => e1361f Q (-(m:ℤ)) r * z^r) :=
    (e1361F_summable Q hQ (-(m:ℤ)) z).of_norm
  have hB : Summable (fun r : ℕ => e1361f Q (-(m:ℤ)-1) r * z^r) :=
    (e1361F_summable Q hQ (-(m:ℤ)-1) z).of_norm
  have hA1 : Summable (fun r : ℕ => Q^(2*m) * (e1361f Q (-(m:ℤ)) (r+1) * z^(r+1))) := by
    have h := (hA.comp_injective (fun i j h => Nat.succ.inj h)).mul_left (Q^(2*m))
    refine h.congr ?_
    intro r
    rfl
  have hAz : Summable (fun r : ℕ => z*Q^m * (e1361f Q (-(m:ℤ)) r * z^r)) := hA.mul_left _
  -- the r = 0 coefficients
  have hEc : e1361Exp (-(m:ℤ)) 0 = m*m - m := by
    have h := e1361Exp_cast (-(m:ℤ)) 0
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.zero_div] at h
    have h' : ((e1361Exp (-(m:ℤ)) 0 : ℕ) : ℤ) = ((m*m - m : ℕ) : ℤ) := by
      rw [h, Nat.cast_sub (by nlinarith [Nat.zero_le m] : m ≤ m*m)]
      push_cast
      ring
    exact_mod_cast h'
  have hEd : e1361Exp (-(m:ℤ)-1) 0 = m*m + m := by
    have h := e1361Exp_cast (-(m:ℤ)-1) 0
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.zero_div] at h
    have h' : ((e1361Exp (-(m:ℤ)-1) 0 : ℕ) : ℤ) = ((m*m + m : ℕ) : ℤ) := by
      rw [h]
      push_cast
      ring
    exact_mod_cast h'
  have hd0 : e1361f Q (-(m:ℤ)-1) 0 = Q^(2*m) * e1361f Q (-(m:ℤ)) 0 := by
    unfold e1361f
    rw [hEc, hEd]
    simp [qPoch]
    rw [show m*m + m = 2*m + (m*m - m) by
      have hle : m ≤ m*m := by nlinarith [Nat.zero_le m]
      omega, pow_add]
  -- termwise recurrence
  have hrec : ∀ r : ℕ,
      e1361f Q (-(m:ℤ)-1) (r+1) * z^(r+1)
        = Q^(2*m) * (e1361f Q (-(m:ℤ)) (r+1) * z^(r+1))
          - z*Q^m * (e1361f Q (-(m:ℤ)) r * z^r) := by
    intro r
    have h := e1361f_rec_neg Q hQ m r
    rw [← h]
    rw [pow_succ]
    ring
  -- summed recurrence
  have hT : (∑' r : ℕ, e1361f Q (-(m:ℤ)-1) (r+1) * z^(r+1))
      = Q^(2*m) * (∑' r : ℕ, e1361f Q (-(m:ℤ)) (r+1) * z^(r+1))
        - z*Q^m * (∑' r : ℕ, e1361f Q (-(m:ℤ)) r * z^r) := by
    have hB1 : Summable (fun r : ℕ => e1361f Q (-(m:ℤ)-1) (r+1) * z^(r+1)) :=
      hB.comp_injective (fun i j h => Nat.succ.inj h)
    have h := hB1.hasSum.congr_fun (fun r => (hrec r).symm)
    have h2 := h.tsum_eq
    rw [Summable.tsum_sub hA1 hAz, tsum_mul_left, tsum_mul_left] at h2
    exact h2.symm
  -- peel off r = 0 on both series
  have hS0 := hA.tsum_eq_zero_add
  have hS1 := hB.tsum_eq_zero_add
  unfold e1361F
  linear_combination hS1 + hT + hd0 - Q^(2*m) * hS0

-- B2: closed forms for `F_n`.

/-- The finite denominator `(zQ; Q)_n` is nonzero on the disk `|z| < 1/4`. -/
lemma e1361_qPoch_mul_ne (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1/4) (n : ℕ) :
    qPoch (z*Q) Q n ≠ 0 := by
  unfold qPoch
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  apply sub_ne_zero.mpr
  intro hzero
  have hlt : ‖(z*Q) * Q^k‖ < 1 := by
    rw [norm_mul, norm_mul, norm_pow]
    have hQ0 : 0 ≤ ‖Q‖ := norm_nonneg _
    have hQ1 : ‖Q‖ ≤ 1 := le_of_lt hQ
    have hk1 : ‖Q‖ ^ k ≤ 1 := pow_le_one₀ hQ0 hQ1
    have h1 : ‖z‖ * ‖Q‖ ≤ (1/4 : ℝ) * 1 :=
      mul_le_mul hz.le hQ1 hQ0 (by norm_num)
    have h2 : ‖z‖ * ‖Q‖ * ‖Q‖ ^ k ≤ ((1/4 : ℝ) * 1) * 1 :=
      mul_le_mul h1 hk1 (pow_nonneg hQ0 k) (by norm_num)
    nlinarith
  rw [← hzero] at hlt
  simp at hlt

/-- B2(i): `F_n(z) = Q^{n²+n} F_0(z)/(zQ;q)_n` for `n ≥ 0`. -/
theorem e1361F_closed_pos (Q : ℂ) (hQ : ‖Q‖ < 1) (z : ℂ) (hz : ‖z‖ < 1/4) (n : ℕ) :
    e1361F Q (n:ℤ) z = Q^(n*n+n) * e1361F Q 0 z / qPoch (z*Q) Q n := by
  have hden : qPoch (z*Q) Q n ≠ 0 := e1361_qPoch_mul_ne Q z hQ hz n
  have hmain : qPoch (z*Q) Q n * e1361F Q (n:ℤ) z = Q^(n*n+n) * e1361F Q 0 z := by
    induction n with
    | zero => simp [qPoch]
    | succ n ih =>
      have hstep := e1361F_step_nat Q hQ n z
      have hzpow : z*Q * Q^n = z*Q^(n+1) := by
        rw [mul_assoc, ← pow_succ']
      rw [qPoch_succ_gen, hzpow]
      calc
        qPoch (z*Q) Q n * (1 - z*Q^(n+1)) * e1361F Q ((n:ℤ)+1) z
            = qPoch (z*Q) Q n * ((1 - z*Q^(n+1)) * e1361F Q ((n:ℤ)+1) z) := by ring
        _ = qPoch (z*Q) Q n * (Q^(2*n+2) * e1361F Q (n:ℤ) z) := by rw [← hstep]
        _ = Q^(2*n+2) * (qPoch (z*Q) Q n * e1361F Q (n:ℤ) z) := by ring
        _ = Q^(2*n+2) * (Q^(n*n+n) * e1361F Q 0 z) := by
              rw [ih (e1361_qPoch_mul_ne Q z hQ hz n)]
        _ = Q^((n+1)*(n+1)+(n+1)) * e1361F Q 0 z := by
              rw [← mul_assoc, ← pow_add, show 2*n+2 + (n*n+n) = (n+1)*(n+1)+(n+1) by ring]
  rw [eq_div_iff hden, mul_comm]
  exact hmain

/-- B2(ii): `F_{-m}(z) = g_m(z) F_0(z)` for `m ≥ 0`. -/
theorem e1361F_closed_neg (Q : ℂ) (hQ : ‖Q‖ < 1) (z : ℂ) (hz : ‖z‖ < 1/4) (m : ℕ) :
    e1361F Q (-(m:ℤ)) z = e1361g Q z m * e1361F Q 0 z := by
  induction m with
  | zero => simp [e1361g]
  | succ m ih =>
    have hstep : e1361F Q (-↑(m+1)) z = (Q^(2*m) - z*Q^m) * e1361F Q (-↑m) z := by
      have h := e1361F_step_neg Q hQ m z
      have hcast : -((m+1 : ℕ) : ℤ) = -(m:ℤ) - 1 := by push_cast; ring
      rwa [← hcast] at h
    rw [hstep, ih]
    unfold e1361g
    rw [Finset.prod_range_succ]
    ring

-- B3: `Φ(z,w) = F_0(z) H(z,w)`.

/-- The nonnegative half of the bilateral Euler series. -/
lemma e1361Phi_pos (Q z w : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1/4)
    (h1 : Summable (fun n : ℕ => Q^(n*n+n) * w^n / qPoch (z*Q) Q n)) :
    HasSum (fun n : ℕ => (-1:ℂ)^n * w^n * e1361F Q (n:ℤ) z)
      (e1361F Q 0 z * (∑' n : ℕ, (-1:ℂ)^n * Q^(n*n+n) * w^n / qPoch (z*Q) Q n)) := by
  have h1' : Summable (fun n : ℕ => (-1:ℂ)^n * Q^(n*n+n) * w^n / qPoch (z*Q) Q n) := by
    apply Summable.of_norm
    refine h1.norm.congr ?_
    intro n
    simp [norm_mul]
  have h := h1'.hasSum.mul_left (e1361F Q 0 z)
  refine h.congr_fun ?_
  intro n
  rw [e1361F_closed_pos Q hQ z hz n]
  ring

/-- The negative half of the bilateral Euler series. -/
lemma e1361Phi_neg (Q z w : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1/4) (hw : w ≠ 0)
    (h2 : Summable (fun m : ℕ => e1361g Q z (m+1) / w^(m+1))) :
    HasSum (fun m : ℕ => (-1:ℂ)^(-((m:ℤ)+1)) * w^(-((m:ℤ)+1)) * e1361F Q (-((m:ℤ)+1)) z)
      (e1361F Q 0 z * (∑' m : ℕ, (-1:ℂ)^(m+1) * e1361g Q z (m+1) / w^(m+1))) := by
  have h2' : Summable (fun m : ℕ => (-1:ℂ)^(m+1) * e1361g Q z (m+1) / w^(m+1)) := by
    apply Summable.of_norm
    refine h2.norm.congr ?_
    intro m
    simp [norm_mul]
  have h := h2'.hasSum.mul_left (e1361F Q 0 z)
  refine h.congr_fun ?_
  intro m
  have hF : e1361F Q (-(↑m+1)) z = e1361g Q z (m+1) * e1361F Q 0 z := by
    have h := e1361F_closed_neg Q hQ z hz (m+1)
    rwa [show -↑(m+1) = -(↑m+1) by push_cast; ring] at h
  rw [hF]
  rw [zpow_neg, zpow_neg]
  rw [show ((m:ℤ)+1) = ((m+1:ℕ):ℤ) by push_cast; ring]
  rw [zpow_natCast, zpow_natCast]
  have hneg1 : ((-1:ℂ)^(m+1))⁻¹ = (-1)^(m+1) := by
    rw [← inv_pow]
    simp
  rw [hneg1]
  ring

/-- B3: the bilateral series `Σ_n (-1)^n w^n F_n(z)` equals `F_0(z) H(z,w)`. -/
theorem e1361Phi_eq (Q z w : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1/4) (hw : w ≠ 0)
    (h1 : Summable (fun n : ℕ => Q^(n*n+n) * w^n / qPoch (z*Q) Q n))
    (h2 : Summable (fun m : ℕ => e1361g Q z (m+1) / w^(m+1))) :
    HasSum (fun n : ℤ => (-1:ℂ)^n * w^n * e1361F Q n z) (e1361F Q 0 z * e1361H Q z w) := by
  have hpos := e1361Phi_pos Q z w hQ hz h1
  have hneg := e1361Phi_neg Q z w hQ hz hw h2
  have h := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => (-1:ℂ)^n * w^n * e1361F Q n z) hpos hneg
  have hH : e1361H Q z w
      = (∑' n : ℕ, (-1:ℂ)^n * Q^(n*n+n) * w^n / qPoch (z*Q) Q n)
        + (∑' m : ℕ, (-1:ℂ)^(m+1) * e1361g Q z (m+1) / w^(m+1)) := by
    rfl
  have hsum : e1361F Q 0 z * e1361H Q z w
      = e1361F Q 0 z * (∑' n : ℕ, (-1:ℂ)^n * Q^(n*n+n) * w^n / qPoch (z*Q) Q n)
        + e1361F Q 0 z * (∑' m : ℕ, (-1:ℂ)^(m+1) * e1361g Q z (m+1) / w^(m+1)) := by
    rw [hH]
    ring
  rw [hsum]
  exact h

-- B4: the rescaled map.

/-- B4: `u · H(z,(1-z)u) = u - 1 + S(z,u)`. -/
theorem e1361H_scaled (Q z u : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1/4) (hu : u ≠ 0)
    (h1 : Summable (fun n : ℕ => Q^(n*n+n) * ((1-z)*u)^n / qPoch (z*Q) Q n))
    (h2 : Summable (fun m : ℕ => e1361g Q z (m+1) / ((1-z)*u)^(m+1))) :
    u * e1361H Q z ((1-z)*u) = u - 1 + e1361S Q z u := by
  have hz1 : 1 - z ≠ 0 := by
    intro h
    have hz' : z = 1 := (sub_eq_zero.mp h).symm
    rw [hz'] at hz
    norm_num at hz
  have h1a : Summable (fun n : ℕ => (-1:ℂ)^n * (Q^(n*n+n) * ((1-z)*u)^n / qPoch (z*Q) Q n)) := by
    apply Summable.of_norm
    refine h1.norm.congr ?_
    intro n
    simp
  have h1' : Summable (fun n : ℕ => u * ((-1:ℂ)^n * Q^(n*n+n) * ((1-z)*u)^n / qPoch (z*Q) Q n)) := by
    refine (h1a.mul_left u).congr ?_
    intro n
    ring
  have h2a : Summable (fun m : ℕ => (-1:ℂ)^(m+1) * (e1361g Q z (m+1) / ((1-z)*u)^(m+1))) := by
    apply Summable.of_norm
    refine h2.norm.congr ?_
    intro m
    simp
  have h2' : Summable (fun m : ℕ => u * ((-1:ℂ)^(m+1) * e1361g Q z (m+1) / ((1-z)*u)^(m+1))) := by
    refine (h2a.mul_left u).congr ?_
    intro m
    ring
  -- `g_{m+1}(z) = (1-z)^{m+1} ∏_{l=1}^{m} ρ_l(z)`.
  have hg : ∀ m : ℕ, e1361g Q z (m+1) = (1-z)^(m+1) * (∏ l ∈ Finset.Ico 1 (m+1), e1361rho Q z l) := by
    intro m
    induction m with
    | zero => simp [e1361g, e1361rho]
    | succ m ih =>
      have hstep : e1361g Q z (m+1+1) = e1361g Q z (m+1) * (Q^(2*(m+1)) - z*Q^(m+1)) := by
        unfold e1361g
        rw [Finset.prod_range_succ]
      rw [hstep, ih]
      have hP : (∏ l ∈ Finset.Ico 1 (m+1+1), e1361rho Q z l)
          = (∏ l ∈ Finset.Ico 1 (m+1), e1361rho Q z l) * e1361rho Q z (m+1) := by
        rw [Finset.prod_Ico_succ_top]
        omega
      rw [hP]
      have hrho : Q^(2*(m+1)) - z*Q^(m+1) = (1-z) * e1361rho Q z (m+1) := by
        unfold e1361rho
        rw [show 2*(m+1) = (m+1) + (m+1) by ring, pow_add]
        field_simp
      rw [hrho, pow_succ]
      ring
  have hA : ∀ n : ℕ, u * ((-1:ℂ)^n * Q^(n*n+n) * ((1-z)*u)^n / qPoch (z*Q) Q n)
      = e1361a Q z u n := by
    intro n
    unfold e1361a
    rw [mul_pow, pow_succ]
    ring
  have hB : ∀ m : ℕ, u * ((-1:ℂ)^(m+1) * e1361g Q z (m+1) / ((1-z)*u)^(m+1))
      = (-1:ℂ)^(m+1) * (∏ l ∈ Finset.Ico 1 (m+1), e1361rho Q z l) / u^m := by
    intro m
    rw [hg m, mul_pow, pow_succ]
    field_simp
    ring
  have ha : Summable (fun n : ℕ => e1361a Q z u n) := h1'.congr (fun n => hA n)
  have hb : Summable (fun m : ℕ => (-1:ℂ)^(m+1) * (∏ l ∈ Finset.Ico 1 (m+1), e1361rho Q z l) / u^m) :=
    h2'.congr (fun m => hB m)
  have hH : e1361H Q z ((1-z)*u)
      = (∑' n : ℕ, (-1:ℂ)^n * Q^(n*n+n) * ((1-z)*u)^n / qPoch (z*Q) Q n)
        + (∑' m : ℕ, (-1:ℂ)^(m+1) * e1361g Q z (m+1) / ((1-z)*u)^(m+1)) := rfl
  rw [hH, mul_add, ← tsum_mul_left, ← tsum_mul_left]
  rw [show (∑' n : ℕ, u * ((-1:ℂ)^n * Q^(n*n+n) * ((1-z)*u)^n / qPoch (z*Q) Q n))
        = ∑' n : ℕ, e1361a Q z u n from by
      apply tsum_congr; intro n; exact hA n]
  rw [show (∑' m : ℕ, u * ((-1:ℂ)^(m+1) * e1361g Q z (m+1) / ((1-z)*u)^(m+1)))
        = ∑' m : ℕ, (-1:ℂ)^(m+1) * (∏ l ∈ Finset.Ico 1 (m+1), e1361rho Q z l) / u^m from by
      apply tsum_congr; intro m; exact hB m]
  rw [ha.tsum_eq_zero_add, hb.tsum_eq_zero_add]
  have ha0 : e1361a Q z u 0 = u := by unfold e1361a; simp [qPoch]
  have hb0 : (-1:ℂ)^(0+1) * (∏ l ∈ Finset.Ico 1 (0+1), e1361rho Q z l) / u^0 = -1 := by
    simp
  rw [ha0, hb0]
  have hbshift : (∑' m : ℕ, (-1:ℂ)^(m+1+1) * (∏ l ∈ Finset.Ico 1 (m+1+1), e1361rho Q z l) / u^(m+1))
      = ∑' m : ℕ, e1361b Q z u (m+2) := by
    apply tsum_congr
    intro m
    unfold e1361b
    rw [show m+2-1 = m+1 by omega]
  rw [hbshift]
  unfold e1361S
  ring

-- B5a: `(Q^{N+1};Q)_n · (Q;Q)_N = (Q;Q)_{N+n}`.

/-- B5a: `qPoch (Q^N * Q) Q n * qPoch Q Q N = qPoch Q Q (N+n)`. -/
lemma e1361_qPoch_add (Q : ℂ) (N n : ℕ) :
    qPoch (Q^N * Q) Q n * qPoch Q Q N = qPoch Q Q (N+n) := by
  unfold qPoch
  rw [Finset.prod_range_add]
  have h2 : (∏ k ∈ Finset.range n, (1 - Q ^ N * Q * Q ^ k))
      = ∏ k ∈ Finset.range n, (1 - Q * Q ^ (N+k)) := by
    apply Finset.prod_congr rfl
    intro k hk
    congr 1
    rw [← pow_succ, ← pow_add, ← pow_succ']
    rw [show N + 1 + k = N + k + 1 by omega]
  rw [h2, mul_comm]

-- B5b: `g` at `z = Q^N`.

/-- B5b(i): `g_m(Q^N) = 0` for `m > N`. -/
lemma e1361g_kinf_zero (Q : ℂ) (N m : ℕ) (h : N < m) :
    e1361g Q (Q^N) m = 0 := by
  unfold e1361g
  apply Finset.prod_eq_zero (Finset.mem_range.mpr h)
  rw [← pow_add, show N + N = 2 * N by ring]
  ring

/-- B5b(ii): for `m ≤ N`, `g_m(Q^N) · (Q;Q)_{N-m} = Q^{m(m-1)} · (Q;Q)_N`. -/
lemma e1361g_kinf_mul (Q : ℂ) (N m : ℕ) (hm : m ≤ N) :
    e1361g Q (Q^N) m * qPoch Q Q (N-m) = Q^(m*m-m) * qPoch Q Q N := by
  induction m with
  | zero => simp [e1361g]
  | succ m ih =>
    have hmN : m ≤ N := Nat.le_of_succ_le hm
    have hg : e1361g Q (Q^N) (m+1) = e1361g Q (Q^N) m * (Q^(2*m) - Q^N * Q^m) := by
      unfold e1361g
      rw [Finset.prod_range_succ]
    have hNm : N - m = N - (m+1) + 1 := by omega
    have ih' := ih hmN
    rw [hNm, qPoch_succ] at ih'
    have hpow : Q^N * Q^m = Q^(2*m) * Q^(N-(m+1)+1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hexp : (m+1)*(m+1) - (m+1) = 2*m + (m*m - m) := by
      have h1 : (m+1)*(m+1) = m*m + 2*m + 1 := by ring
      have hle : m ≤ m*m := Nat.le_mul_self m
      omega
    rw [hg, hpow, hexp, pow_add]
    linear_combination Q^(2*m) * ih'

-- Summability of the `KInf` series.

/-- `ch13KInf` is summable for every `x`. -/
lemma e1361KInf_summable (Q x : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (fun k : ℕ => Q^(k*k+k) * x^k / qPoch Q Q k) := by
  by_cases hx : x = 0
  · subst hx
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    have hk0 : k ≠ 0 := by simpa using hk
    simp [hk0]
  by_cases hQ0 : Q = 0
  · subst hQ0
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    have hk0 : k ≠ 0 := by simpa using hk
    have hpos : k*k+k ≠ 0 := by have := Nat.pos_of_ne_zero hk0; omega
    rw [zero_pow hpos, zero_mul, zero_div]
  have hQpos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hnorm : ∀ k : ℕ, ‖Q^(k*k+k) * x^k / qPoch Q Q k‖
      = ‖Q‖^(k*k+k) * ‖x‖^k / ‖qPoch Q Q k‖ := by
    intro k; simp only [norm_mul, norm_div, norm_pow]
  have hQshift : Tendsto (fun k : ℕ => Q^(k+1)) atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => Q^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
    simpa [pow_succ] using h.mul tendsto_const_nhds
  have hden : Tendsto (fun k : ℕ => ‖1 - Q^(k+1)‖) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => 1 - Q^(k+1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hQshift
    simpa using h1.norm
  have hg2 : Tendsto (fun k : ℕ => 2*k+2) atTop atTop :=
    tendsto_atTop_atTop.2 (fun b => ⟨b, fun k hk => by omega⟩)
  have hpow2 : Tendsto (fun k : ℕ => ‖Q‖^(2*k+2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ).comp hg2
  have hlim : Tendsto (fun k : ℕ => ‖Q‖^(2*k+2) * ‖x‖ / ‖1 - Q^(k+1)‖) atTop (𝓝 0) := by
    have h := (hpow2.mul_const ‖x‖).div hden one_ne_zero
    rwa [zero_mul, zero_div] at h
  have hratio : ∀ k : ℕ, ‖Q‖^(2*k+2) * ‖x‖ / ‖1 - Q^(k+1)‖
      = ‖Q^((k+1)*(k+1)+(k+1)) * x^(k+1) / qPoch Q Q (k+1)‖
        / ‖Q^(k*k+k) * x^k / qPoch Q Q k‖ := by
    intro k
    have hP : ‖qPoch Q Q k‖ ≠ 0 := norm_ne_zero_iff.mpr (qPoch_self_ne Q hQ k)
    have hD : ‖1 - Q^(k+1)‖ ≠ 0 := norm_ne_zero_iff.mpr (e1361_one_sub_pow_ne Q hQ k)
    have hQn : ‖Q‖ ≠ 0 := hQpos.ne'
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [hnorm (k+1), hnorm k, qPoch_succ, norm_mul (qPoch Q Q k),
      show (k+1)*(k+1)+(k+1) = (k*k+k) + (2*k+2) by ring,
      pow_add ‖Q‖ (k*k+k) (2*k+2), pow_succ ‖x‖ k]
    field_simp <;> ring
  have hne : ∀ᶠ k : ℕ in atTop, Q^(k*k+k) * x^k / qPoch Q Q k ≠ 0 :=
    Eventually.of_forall fun k =>
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hQ0) (pow_ne_zero _ hx)) (qPoch_self_ne Q hQ k)
  exact summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one hne
    (hlim.congr hratio)

-- B5: the collapse at `z = Q^N`.

/-- B5: `H(Q^N, w) = (q;q)_N (-1)^N Q^{N²-N} w^{-N} KInf(-w Q^{-2N})` for `N ≥ 1`, `Q ≠ 0`. -/
theorem e1361H_kinf (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (N : ℕ) (hN : 0 < N)
    (w : ℂ) (hw : w ≠ 0) :
    e1361H Q (Q^N) w =
      qPoch Q Q N * (-1:ℂ)^N * Q^(N*N-N) / w^N * ch13KInf Q (-w / Q^(2*N)) := by
  set x : ℂ := -w / Q^(2*N) with hx
  set P : ℂ := qPoch Q Q N * (-1:ℂ)^N * Q^(N*N-N) / w^N with hP
  have htermK : ∀ k : ℕ, Q^(k*k+k) * x^k / qPoch Q Q k
      = Q^(k*k+k) * (-w / Q^(2*N))^k / qPoch Q Q k := by
    intro k; rw [hx]
  have hK : Summable (fun k : ℕ => Q^(k*k+k) * x^k / qPoch Q Q k) :=
    e1361KInf_summable Q x hQ
  have hKtail : Summable (fun n : ℕ => Q^((n+N)*(n+N)+(n+N)) * x^(n+N) / qPoch Q Q (n+N)) :=
    (summable_nat_add_iff (f := fun k : ℕ => Q^(k*k+k) * x^k / qPoch Q Q k) N).mpr hK
  have hQa : Q^(N*N-N) = Q^(N*N) / Q^N := by
    rw [eq_div_iff (pow_ne_zero N hQ0), ← pow_add, Nat.sub_add_cancel (Nat.le_mul_self N)]
  have hxpow : ∀ k : ℕ, x^k = (-1:ℂ)^k * w^k / Q^(2*N*k) := by
    intro k
    rw [hx, div_pow (-w) (Q^(2*N)) k, neg_pow w k, ← pow_mul Q (2*N) k]
  have hB : qPoch Q Q N ≠ 0 := qPoch_self_ne Q hQ N
  have hterm1 : ∀ n : ℕ, (-1:ℂ)^n * Q^(n*n+n) * w^n / qPoch (Q^N * Q) Q n
      = P * (Q^((n+N)*(n+N)+(n+N)) * x^(n+N) / qPoch Q Q (n+N)) := by
    intro n
    have hden := e1361_qPoch_add Q N n
    have hA : qPoch (Q^N * Q) Q n ≠ 0 := by
      intro h0; apply qPoch_self_ne Q hQ (N+n); rw [← hden, h0, zero_mul]
    have hden' : qPoch Q Q (n+N) = qPoch (Q^N * Q) Q n * qPoch Q Q N := by
      rw [hden, Nat.add_comm n N]
    rw [hden', hxpow (n+N), hP, hQa, pow_add (-1:ℂ) n N]
    rcases Nat.even_or_odd N with hNe | hNo
    · rw [hNe.neg_one_pow]; field_simp <;> ring
    · rw [hNo.neg_one_pow]; field_simp <;> ring
  have hterm2 : ∀ m : ℕ, m < N → (-1:ℂ)^(m+1) * e1361g Q (Q^N) (m+1) / w^(m+1)
      = P * (Q^((N-1-m)*(N-1-m)+(N-1-m)) * x^(N-1-m) / qPoch Q Q (N-1-m)) := by
    intro m hm
    rw [show N - 1 - m = N - (m+1) by omega]
    obtain ⟨k, hkN⟩ : ∃ k, N - (m+1) = k := ⟨_, rfl⟩
    have hNk : N = k + (m+1) := by omega
    have hR : qPoch Q Q k ≠ 0 := qPoch_self_ne Q hQ k
    have hg := e1361g_kinf_mul Q N (m+1) hm
    have hexp : (m+1)*(m+1) - (m+1) = m*m + m := by
      have h1 : (m+1)*(m+1) = m*m + 2*m + 1 := by ring
      omega
    rw [hkN, hexp] at hg
    have hgk : e1361g Q (Q^N) (m+1) = Q^(m*m+m) * qPoch Q Q N / qPoch Q Q k := by
      rw [eq_div_iff hR]; exact hg
    rw [hkN, hgk, hxpow k, hP, hQa]
    rw [hNk, pow_add (-1:ℂ) k (m+1)]
    have hB' : qPoch Q Q (k+(m+1)) ≠ 0 := qPoch_self_ne Q hQ _
    rcases Nat.even_or_odd k with hke | hko
    · rw [hke.neg_one_pow]; field_simp <;> ring
    · rw [hko.neg_one_pow]; field_simp <;> ring
  have hMzero : ∀ m : ℕ, N ≤ m → (-1:ℂ)^(m+1) * e1361g Q (Q^N) (m+1) / w^(m+1) = 0 := by
    intro m hm
    rw [e1361g_kinf_zero Q N (m+1) (by omega)]
    simp
  -- (optional; unused below)
  have hS1 : Summable (fun n : ℕ => (-1:ℂ)^n * Q^(n*n+n) * w^n / qPoch (Q^N * Q) Q n) :=
    (hKtail.mul_left P).congr (fun n => (hterm1 n).symm)
  have hS2 : Summable (fun m : ℕ => (-1:ℂ)^(m+1) * e1361g Q (Q^N) (m+1) / w^(m+1)) :=
    summable_of_ne_finset_zero (s := Finset.range N)
      (fun m hm => hMzero m (by simpa using hm))
  -- the first series
  have hS1eq : (∑' n : ℕ, (-1:ℂ)^n * Q^(n*n+n) * w^n / qPoch (Q^N * Q) Q n)
      = P * (∑' n : ℕ, Q^((n+N)*(n+N)+(n+N)) * x^(n+N) / qPoch Q Q (n+N)) := by
    rw [← tsum_mul_left]
    exact tsum_congr hterm1
  -- the second series is finite
  have hS2fin : (∑' m : ℕ, (-1:ℂ)^(m+1) * e1361g Q (Q^N) (m+1) / w^(m+1))
      = ∑ m ∈ Finset.range N, (-1:ℂ)^(m+1) * e1361g Q (Q^N) (m+1) / w^(m+1) := by
    exact tsum_eq_sum (fun m hm => hMzero m (by simpa using hm))
  have hS2eq : (∑' m : ℕ, (-1:ℂ)^(m+1) * e1361g Q (Q^N) (m+1) / w^(m+1))
      = P * (∑ k ∈ Finset.range N, Q^(k*k+k) * x^k / qPoch Q Q k) := by
    rw [hS2fin, Finset.mul_sum]
    refine (Finset.sum_congr rfl (fun m hm => hterm2 m (Finset.mem_range.mp hm))).trans ?_
    exact Finset.sum_range_reflect (fun k => P * (Q^(k*k+k) * x^k / qPoch Q Q k)) N
  -- the `KInf` series splits at `N`
  have hKsplit : ch13KInf Q x
      = (∑ k ∈ Finset.range N, Q^(k*k+k) * x^k / qPoch Q Q k)
        + (∑' n : ℕ, Q^((n+N)*(n+N)+(n+N)) * x^(n+N) / qPoch Q Q (n+N)) := by
    unfold ch13KInf
    exact (hK.sum_add_tsum_nat_add N).symm
  unfold e1361H
  rw [hS1eq, hS2eq, hKsplit, hP]
  ring

-- B6: `S(0,1) = 0`.

/-- B6: `S(0,1) = 0`. -/
theorem e1361S_zero (Q : ℂ) : e1361S Q 0 1 = 0 := by
  have ha : ∀ n : ℕ, e1361a Q 0 1 (n+1) = (-1:ℂ)^(n+1) * Q^((n+1)*(n+2)) := by
    intro n
    unfold e1361a
    rw [show (n+1)*(n+1) + (n+1) = (n+1)*(n+2) by ring]
    simp [qPoch]
  have hb : ∀ n : ℕ, e1361b Q 0 1 (n+2) = (-1:ℂ)^(n+2) * Q^((n+1)*(n+2)) := by
    intro n
    unfold e1361b e1361rho
    simp only [sub_zero, one_pow, div_one]
    have hprod : (∏ l ∈ Finset.Ico 1 (n+2), Q^l * Q^l) = Q^((n+1)*(n+2)) := by
      have h1 : (∏ l ∈ Finset.Ico 1 (n+2), Q^l * Q^l)
          = ∏ l ∈ Finset.Ico 1 (n+2), Q^(2*l) := by
        apply Finset.prod_congr rfl
        intro l hl
        rw [← pow_add Q l l]
        congr 1
        omega
      rw [h1, Finset.prod_pow_eq_pow_sum]
      congr 1
      have hsum : ∀ m : ℕ, (∑ l ∈ Finset.Ico 1 (m+2), 2 * l) = (m+1) * (m+2) := by
        intro m
        induction m with
        | zero => decide
        | succ k ih =>
          rw [show k + 1 + 2 = (k + 2) + 1 by ring,
            Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 2), ih]
          ring
      exact hsum n
    rw [hprod]
  have hAB : (fun n : ℕ => e1361a Q 0 1 (n+1)) = fun n => - e1361b Q 0 1 (n+2) := by
    funext n
    rw [ha n, hb n]
    have hp : (-1:ℂ)^(n+1) = -((-1:ℂ)^(n+2)) := by
      rw [show n+2 = (n+1)+1 by omega, pow_succ]
      ring
    rw [hp]
    ring
  unfold e1361S
  rw [hAB, tsum_neg]
  ring

-- B7: the exact cancellation `a_1 + b_2`.

/-- B7: `a_1(z,1) + b_2(z,1) = -Qz(1-Q)²/((1-zQ)(1-z))`. -/
theorem e1361_a1b2 (Q z : ℂ) (hz : z ≠ 1) (hzq : 1 - z*Q ≠ 0) :
    e1361a Q z 1 1 + e1361b Q z 1 2 = -(Q*z*(1-Q)^2) / ((1 - z*Q) * (1 - z)) := by
  have hz' : (1:ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hP : qPoch (z*Q) Q 1 = 1 - z*Q := by
    unfold qPoch
    rw [Finset.prod_range_one, pow_zero, mul_one]
  have hI : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  unfold e1361a e1361b e1361rho
  rw [hP, hI, Finset.prod_singleton]
  field_simp [hzq, hz']
  ring

end
end RamanujanLostNotebook.PartI


