-- Prove2me | Definitions.hex_6e.hex_7e.Def_RNotes_P2M_PartI_cubic_cf_ccl_r2
-- name    : RNotes_P2M_PartI_cubic_cf_ccl_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:26:39.940312+00:00
-- url     : https://prove2.me/theorems/6e7e4dca-5888-506c-8897-8d9d1edfe0a7
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_ccl
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_ccl` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 53 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_ccl of the rnote repository at 702b352d.

import Definitions.hex_2e.hex_da.Def_RNotes_P2M_PartI_cubic_cf_limit_r2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

set_option maxHeartbeats 1000000

open Filter Topology
open scoped BigOperators

namespace RamanujanLostNotebook.PartI

noncomputable section

/-- The `n`-th summand of the LHS of the CCL master identity. -/
noncomputable def tL (q a b c : ℂ) (n : ℕ) : ℂ :=
  RNotesQseries.qPoch (a/c) (q^2) n * (-c)^n * q^(n*n+n) /
    (RNotesQseries.qPoch (q^2) (q^2) n * RNotesQseries.qPoch (b*(q^2)) (q^2) n)

/-- The `n`-th term of the LHS sum. -/
noncomputable def FL (q a b c : ℂ) (N n : ℕ) : ℂ :=
  tL q a b c n / RNotesQseries.qPochhammer (q^2) (N - n)

/-- The LHS of the CCL master identity. -/
noncomputable def LS (q a b c : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N+1), FL q a b c N n

/-- The telescoping certificate for the LHS. -/
noncomputable def GcertL (q a b c : ℂ) (N n : ℕ) : ℂ :=
  -((q^2)^(2*(N+2-n))) * (1-(q^2)^n) * (1-b*(q^2)^n) * tL q a b c n /
    RNotesQseries.qPochhammer (q^2) (N+2-n)

/-- The regularised `n`-th summand of the RHS. -/
noncomputable def aR (q a b c : ℂ) (n : ℕ) : ℂ :=
  RNotesQseries.qPoch (a/b) (q^2) n * RNotesQseries.qPoch (a/c) (q^2) n *
    (-b*c)^n * q^(3*n*n+n) /
    (RNotesQseries.qPoch (q^2) (q^2) n *
      RNotesQseries.qPoch (b*(q^2)) (q^2) n *
      RNotesQseries.qPoch (c*(q^2)) (q^2) n)

/-- The regularised `n`-th term of the RHS sum. -/
noncomputable def FRr (q a b c : ℂ) (N n : ℕ) : ℂ :=
  if n = 0 then
    RNotesQseries.qPoch (c*(q^2)) (q^2) N /
      (RNotesQseries.qPochhammer (q^2) N * RNotesQseries.qPoch (a*(q^2)) (q^2) N)
  else
    RNotesQseries.qPoch (c*(q^2)) (q^2) N * (1 - a*(q^2)^(2*n)) * aR q a b c n /
      (RNotesQseries.qPochhammer (q^2) (N-n) *
        RNotesQseries.qPoch (a*(q^2)^n) (q^2) (N+1))

/-- The regularised RHS of the CCL master identity. -/
noncomputable def RSr (q a b c : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N+1), FRr q a b c N n

/-- The telescoping certificate for the regularised RHS. -/
noncomputable def GRr (q a b c : ℂ) (N n : ℕ) : ℂ :=
  if n = 0 then 0
  else
    -(RNotesQseries.qPoch (c*(q^2)) (q^2) (N+1)) * (q^2)^(2*(N+2-n)) *
      (1-(q^2)^n) * (1-b*(q^2)^n) * (1-c*(q^2)^n) * aR q a b c n /
      (RNotesQseries.qPochhammer (q^2) (N+2-n) *
        RNotesQseries.qPoch (a*(q^2)^n) (q^2) (N+2))

/-- The non-regularised `n`-th summand of the RHS. -/
noncomputable def aH (q a b c : ℂ) (n : ℕ) : ℂ :=
  RNotesQseries.qPoch a (q^2) n * aR q a b c n

/-- The non-regularised `n`-th term of the RHS sum. -/
noncomputable def FR (q a b c : ℂ) (N n : ℕ) : ℂ :=
  RNotesQseries.qPoch (c*(q^2)) (q^2) N * (1 - a*(q^2)^(2*n)) * aH q a b c n /
    (RNotesQseries.qPochhammer (q^2) (N-n) *
      RNotesQseries.qPoch a (q^2) (N+n+1))

/-- The non-regularised RHS of the CCL master identity. -/
noncomputable def RS (q a b c : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N+1), FR q a b c N n

/-- The `σ0` coefficient of the recurrence. -/
noncomputable def σ0 (q c : ℂ) (N : ℕ) : ℂ := (q^2)*(1 - c*(q^2)^(N+1))
/-- The `σ1` coefficient of the recurrence. -/
noncomputable def σ1 (q a b c : ℂ) (N : ℕ) : ℂ :=
  -(1+q^2) + (1+b+c)*(q^2)^(N+2) - a*(q^2)^(2*N+3)
/-- The `σ2` coefficient of the recurrence. -/
noncomputable def σ2 (q b : ℂ) (N : ℕ) : ℂ :=
  (1 - (q^2)^(N+2))*(1 - b*(q^2)^(N+2))

/-- `qPoch_add`: qPoch z p (m+k) = qPoch z p m * qPoch (z*p^m) p k. -/
lemma qPoch_add (z p : ℂ) (m k : ℕ) :
    RNotesQseries.qPoch z p (m+k) =
      RNotesQseries.qPoch z p m * RNotesQseries.qPoch (z*p^m) p k := by
  rw [qPoch_eq_prod, qPoch_eq_prod, qPoch_eq_prod]
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [pow_add]
  ring

/-- `qPoch_succ_front`: qPoch z p (k+1) = (1 - z) * qPoch (z*p) p k. -/
lemma qPoch_succ_front (z p : ℂ) (k : ℕ) :
    RNotesQseries.qPoch z p (k+1) =
      (1 - z) * RNotesQseries.qPoch (z*p) p k := by
  conv_lhs => rw [show k + 1 = 1 + k by omega]
  rw [qPoch_add z p 1 k]
  simp

/-- `qPochhammer_eq_qPoch`: qPochhammer p n = qPoch p p n. -/
lemma qPochhammer_eq_qPoch (p : ℂ) (n : ℕ) :
    RNotesQseries.qPochhammer p n = RNotesQseries.qPoch p p n := by
  rw [qPochhammer_eq_prod_range, qPoch_eq_prod]
  apply Finset.prod_congr rfl
  intro k hk
  rw [pow_succ]
  ring

/-- `qPoch z p n = qPoch z p (n+1) / (1 - z*p^n)`. -/
lemma qPoch_div (z p : ℂ) (n : ℕ) (h : 1 - z*p^n ≠ 0) :
    RNotesQseries.qPoch z p n = RNotesQseries.qPoch z p (n+1) / (1 - z*p^n) := by
  have hs := RNotesQseries.qPoch_succ z p n
  field_simp
  rw [hs]

/-- `qPochhammer p n = qPochhammer p (n+1) / (1 - p^(n+1))`. -/
lemma qPochhammer_div (p : ℂ) (n : ℕ) (h : 1 - p^(n+1) ≠ 0) :
    RNotesQseries.qPochhammer p n = RNotesQseries.qPochhammer p (n+1) / (1 - p^(n+1)) := by
  have hs := RNotesQseries.qPochhammer_succ p n
  field_simp
  rw [hs]

/-- `qPoch z p (N+2) = qPoch z p N * (1 - z*p^N) * (1 - z*p^(N+1))`. -/
lemma qPoch_add_two (z p : ℂ) (N : ℕ) :
    RNotesQseries.qPoch z p (N+2) =
      RNotesQseries.qPoch z p N * (1 - z*p^N) * (1 - z*p^(N+1)) := by
  rw [show N+2 = (N+1)+1 by omega, RNotesQseries.qPoch_succ,
    RNotesQseries.qPoch_succ]

/-- Nonvanishing of `qPoch p p n` under the hypothesis `hp`. -/
lemma qPoch_pp_ne_zero (q : ℂ) (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0) (n : ℕ) :
    RNotesQseries.qPoch (q^2) (q^2) n ≠ 0 := by
  rw [qPoch_eq_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have h : q^2 * (q^2)^k = (q^2)^(k+1) := by rw [pow_succ]; ring
  rw [h]
  exact hp k

/-- Nonvanishing of `qPoch (b*p) p n` under the hypothesis `hbp`. -/
lemma qPoch_bp_ne_zero (q b : ℂ) (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0) (n : ℕ) :
    RNotesQseries.qPoch (b*(q^2)) (q^2) n ≠ 0 := by
  rw [qPoch_eq_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have h : b * (q^2) * (q^2)^k = b * (q^2)^(k+1) := by ring
  rw [h]
  exact hbp k

/-- Nonvanishing of `qPoch (c*p) p n` under the hypothesis `hcp`. -/
lemma qPoch_cp_ne_zero (q c : ℂ) (hcp : ∀ k : ℕ, 1 - c * (q^2)^(k+1) ≠ 0) (n : ℕ) :
    RNotesQseries.qPoch (c*(q^2)) (q^2) n ≠ 0 := by
  rw [qPoch_eq_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have h : c * (q^2) * (q^2)^k = c * (q^2)^(k+1) := by ring
  rw [h]
  exact hcp k

/-- Nonvanishing of `qPoch (a*p^j) p n` for `j ≥ 1` under the hypothesis `hap`. -/
lemma qPoch_apow_ne_zero (q a : ℂ) (hap : ∀ k : ℕ, 1 - a * (q^2)^(k+1) ≠ 0)
    (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    RNotesQseries.qPoch (a*(q^2)^j) (q^2) n ≠ 0 := by
  rw [qPoch_eq_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have h : a * (q^2)^j * (q^2)^k = a * (q^2)^(j+k) := by ring
  rw [h]
  have h' : j + k = (j + k - 1) + 1 := by omega
  rw [h']
  exact hap (j+k-1)

/-- Nonvanishing of `qPochhammer p n` under the hypothesis `hp`. -/
lemma qPochhammer_ne_zero (q : ℂ) (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0) (n : ℕ) :
    RNotesQseries.qPochhammer (q^2) n ≠ 0 := by
  rw [qPochhammer_eq_qPoch]
  exact qPoch_pp_ne_zero q hp n

/-- Nonvanishing of `σ2 N` under the hypotheses `hp` and `hbp`. -/
lemma sigma2_ne_zero (q b : ℂ) (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0)
    (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0) (N : ℕ) :
    σ2 q b N ≠ 0 := by
  unfold σ2
  apply mul_ne_zero
  · have h : N + 2 = (N+1) + 1 := by omega
    rw [h]
    exact hp (N+1)
  · have h : N + 2 = (N+1) + 1 := by omega
    rw [h]
    exact hbp (N+1)

/-- Exponent identity: `q^((n+1)*(n+1)+(n+1)) = q^(n*n+n) * q^2 * (q^2)^n`. -/
lemma q_exp1 (q : ℂ) (n : ℕ) :
    q^((n+1)*(n+1)+(n+1)) = q^(n*n+n) * q^2 * (q^2)^n := by
  rw [← pow_mul]
  rw [mul_assoc, ← pow_add, ← pow_add]
  congr 1
  ring

/-- Exponent identity: `q^(3*(n+1)*(n+1)+(n+1)) = q^(3*n*n+n) * q^4 * ((q^2)^n)^3`. -/
lemma q_exp2 (q : ℂ) (n : ℕ) :
    q^(3*(n+1)*(n+1)+(n+1)) = q^(3*n*n+n) * q^4 * ((q^2)^n)^3 := by
  rw [← pow_mul, ← pow_mul]
  rw [mul_assoc, ← pow_add, ← pow_add]
  congr 1
  ring

/-- Exponent identity: `q^(4*n) = ((q^2)^n)^2`. -/
lemma q_exp3 (q : ℂ) (n : ℕ) :
    q^(4*n) = ((q^2)^n)^2 := by
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

/-- Algebraic core of `tL_succ_eq`, over plain variables. -/
lemma tL_ratio_aux (A Cn Qn D1 D2 P X a b c : ℂ) (hc : c ≠ 0)
    (hD1 : D1 ≠ 0) (hD2 : D2 ≠ 0) (hE1 : 1 - P*X ≠ 0) (hE2 : 1 - b*P*X ≠ 0) :
    A*(1 - a/c*X) * (Cn*(-c)) * (Qn*P*X) / (D1*(1 - P*X) * (D2*(1 - b*P*X))) =
      -(c - a*X) * P * X * (A*Cn*Qn/(D1*D2)) / ((1 - P*X)*(1 - b*P*X)) := by
  have key : (1 - a/c*X) * (-c) = -(c - a*X) := by
    linear_combination (a*X) * mul_inv_cancel₀ hc
  rw [mul_div_assoc', div_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hD1 hE1) (mul_ne_zero hD2 hE2))
      (mul_ne_zero (mul_ne_zero hD1 hD2) (mul_ne_zero hE1 hE2))]
  linear_combination (A*Cn*Qn*P*X*(D1*D2*((1 - P*X)*(1 - b*P*X)))) * key

/-- `tL_succ_eq`: the ratio lemma for `tL`, in the form needed for telescoping. -/
lemma tL_succ_eq (q a b c : ℂ) (hc : c ≠ 0)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0)
    (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0) (n : ℕ) :
    tL q a b c (n+1) = -(c - a*(q^2)^n) * (q^2) * (q^2)^n * tL q a b c n /
      ((1 - (q^2)^(n+1)) * (1 - b*(q^2)^(n+1))) := by
  have h1 := qPoch_pp_ne_zero q hp n
  have h2 := qPoch_bp_ne_zero q b hbp n
  have h3 : 1 - q^2*(q^2)^n ≠ 0 := by rw [← pow_succ']; exact hp n
  have h4 : 1 - b*(q^2)*(q^2)^n ≠ 0 := by
    rw [mul_assoc, ← pow_succ']; exact hbp n
  have e1 : (1:ℂ) - (q^2)^(n+1) = 1 - q^2*(q^2)^n := by ring
  have e2 : (1:ℂ) - b*(q^2)^(n+1) = 1 - b*(q^2)*(q^2)^n := by ring
  unfold tL
  simp only [RNotesQseries.qPoch_succ]
  rw [pow_succ (-c) n, q_exp1, e1, e2]
  exact tL_ratio_aux _ _ _ _ _ _ _ a b c hc h1 h2 h3 h4

/-- `tL_succ`: the ratio lemma for `tL`. -/
lemma tL_succ (q a b c : ℂ) (hc : c ≠ 0)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0)
    (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0) (n : ℕ) :
    (1 - (q^2)*(q^2)^n)*(1 - b*(q^2)*(q^2)^n) * tL q a b c (n+1) =
      -(c - a*(q^2)^n) * (q^2) * (q^2)^n * tL q a b c n := by
  rw [tL_succ_eq q a b c hc hp hbp n]
  have h5 := hp n
  have h6 := hbp n
  field_simp
  ring

/-- Algebraic core of `aR_succ`, over plain variables. -/
lemma aR_ratio_aux (A1 A2 Cn Qn D1 D2 D3 P X a b c : ℂ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hD1 : D1 ≠ 0) (hD2 : D2 ≠ 0) (hD3 : D3 ≠ 0)
    (hE1 : 1 - P*X ≠ 0) (hE2 : 1 - b*P*X ≠ 0) (hE3 : 1 - c*P*X ≠ 0) :
    (1 - P*X)*(1 - b*P*X)*(1 - c*P*X) *
      (A1*(1 - a/b*X) * (A2*(1 - a/c*X)) * (Cn*(-b*c)) * (Qn*P^2*X^3) /
        (D1*(1 - P*X) * (D2*(1 - b*P*X)) * (D3*(1 - c*P*X)))) =
      -(P^2*X^3) * (b - a*X) * (c - a*X) * (A1*A2*Cn*Qn/(D1*D2*D3)) := by
  have keyb : (1 - a/b*X) * (-b) = -(b - a*X) := by
    linear_combination (a*X) * mul_inv_cancel₀ hb
  have keyc : (1 - a/c*X) * c = c - a*X := by
    linear_combination (-(a*X)) * mul_inv_cancel₀ hc
  rw [mul_div_assoc', mul_div_assoc',
    div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hD1 hE1) (mul_ne_zero hD2 hE2))
        (mul_ne_zero hD3 hE3))
      (mul_ne_zero (mul_ne_zero hD1 hD2) hD3)]
  linear_combination
    (A1*A2*Cn*Qn*P^2*X^3*(D1*D2*D3)*((1 - P*X)*(1 - b*P*X)*(1 - c*P*X)) *
        ((1 - a/c*X)*c)) * keyb +
    (A1*A2*Cn*Qn*P^2*X^3*(D1*D2*D3)*((1 - P*X)*(1 - b*P*X)*(1 - c*P*X)) *
        (-(b - a*X))) * keyc

set_option maxHeartbeats 1000000 in
/-- `aR_succ`: the ratio lemma for `aR`. -/
lemma aR_succ (q a b c : ℂ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0)
    (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0)
    (hcp : ∀ k : ℕ, 1 - c * (q^2)^(k+1) ≠ 0) (n : ℕ) :
    (1 - (q^2)*(q^2)^n)*(1 - b*(q^2)*(q^2)^n)*(1 - c*(q^2)*(q^2)^n) * aR q a b c (n+1) =
      -((q^2)^2*((q^2)^n)^3) * (b - a*(q^2)^n)*(c - a*(q^2)^n) * aR q a b c n := by
  have h1 := qPoch_pp_ne_zero q hp n
  have h2 := qPoch_bp_ne_zero q b hbp n
  have h3 := qPoch_cp_ne_zero q c hcp n
  have h4 : 1 - q^2*(q^2)^n ≠ 0 := by rw [← pow_succ']; exact hp n
  have h5 : 1 - b*(q^2)*(q^2)^n ≠ 0 := by rw [mul_assoc, ← pow_succ']; exact hbp n
  have h6 : 1 - c*(q^2)*(q^2)^n ≠ 0 := by rw [mul_assoc, ← pow_succ']; exact hcp n
  have e4 : q^4 = (q^2)^2 := by ring
  unfold aR
  simp only [RNotesQseries.qPoch_succ]
  rw [pow_succ (-b*c) n, q_exp2, e4]
  exact aR_ratio_aux _ _ _ _ _ _ _ _ _ a b c hb hc h1 h2 h3 h4 h5 h6

/-- The kernel identity `K_L`. -/
lemma kernel_L (p a b c x y : ℂ) :
    (1-p^2*x*y)*(1-b*p^2*x*y)
      + (-(1+p)+(1+b+c)*p^2*x*y - a*p^3*x^2*y^2)*(1 - p^2*y)
      + (p*(1-c*p*x*y))*(1 - p*y)*(1 - p^2*y)
      = p^3*y^2*x*(c - a*x)*(1 - p^2*y) + p^4*y^2*(1 - x)*(1 - b*x) := by
  ring

/-- The kernel identity `K_R`. -/
lemma kernel_R (p a b c x y : ℂ) :
    (1 - a*x^2) * (
      (1-p^2*x*y)*(1-b*p^2*x*y)*(1 - c*p*x*y)*(1 - c*p^2*x*y)
      + (-(1+p)+(1+b+c)*p^2*x*y - a*p^3*x^2*y^2)*(1 - c*p*x*y)*(1 - p^2*y)*(1 - a*p^2*x^2*y)
      + (p*(1-c*p*x*y))*(1 - p*y)*(1 - p^2*y)*(1 - a*p*x^2*y)*(1 - a*p^2*x^2*y))
      = p^4*y^2*(1 - c*p*x*y) *
        (x^3*(1 - p^2*y)*(1 - a*x)*(b - a*x)*(c - a*x)
         + (1 - x)*(1 - b*x)*(1 - c*x)*(1 - a*p^2*x^2*y)) := by
  ring

/-- The kernel identity `K_R0`. -/
lemma kernel_R0 (p a b c P : ℂ) :
    (1-p^2*P)*(1-b*p^2*P)*(1 - c*p*P)*(1 - c*p^2*P)
      + (-(1+p)+(1+b+c)*p^2*P - a*p^3*P^2)*(1 - c*p*P)*(1 - p^2*P)*(1 - a*p^2*P)
      + (p*(1-c*p*P))*(1 - p*P)*(1 - p^2*P)*(1 - a*p*P)*(1 - a*p^2*P)
      = (1-c*p*P)*p^4*P^2*(b-a)*(c-a)*(1-p^2*P) := by
  ring

/-- Plain-variable core of `R_tele` (kernel `K_R`). -/
lemma R_tele_aux (p x y T P C A a b c : ℂ) :
    (1-p^2*x*y)*(1-b*p^2*x*y) * (C*T/(P*A) * (1-a*x^2)*(1-c*p*x*y)*(1-c*p^2*x*y))
      + (-(1+p)+(1+b+c)*(p^2*x*y) - a*(p^3*x^2*y^2)) *
          (C*T/(P*A) * (1-a*x^2)*(1-c*p*x*y)*(1-p^2*y)*(1-a*p^2*x^2*y))
      + p*(1-c*(p*x*y)) *
          (C*T/(P*A) * (1-a*x^2)*(1-p*y)*(1-p^2*y)*(1-a*p*x^2*y)*(1-a*p^2*x^2*y))
    = C*T/(P*A) * (p^4*y^2*x^3*(1-c*p*x*y)*(1-p^2*y)*(1-a*x)*(b-a*x)*(c-a*x))
      - C*T/(P*A) * (-(p^4*y^2)*(1-c*p*x*y)*(1-x)*(1-b*x)*(1-c*x)*(1-a*p^2*x^2*y)) := by
  linear_combination (C*T/(P*A)) * kernel_R p a b c x y

/-- Plain-variable core of `R_tele` at `n = 0` (kernel `K_R0`). -/
lemma R0_tele_aux (p P0 T Q C A a b c : ℂ) :
    (1-p^2*P0)*(1-b*p^2*P0) * (C/(Q*A) * (1-c*p*P0)*(1-c*p^2*P0))
      + (-(1+p)+(1+b+c)*(p^2*P0) - a*(p^3*P0^2)) *
          (C/(Q*A) * (1-c*p*P0)*(1-p^2*P0)*(1-a*p^2*P0))
      + p*(1-c*(p*P0)) *
          (C/(Q*A) * (1-p*P0)*(1-p^2*P0)*(1-a*p*P0)*(1-a*p^2*P0))
    = C/(Q*A) * ((1-c*p*P0)*p^4*P0^2*(b-a)*(c-a)*(1-p^2*P0)) := by
  linear_combination (C/(Q*A)) * kernel_R0 p a b c P0

/-- The telescoping identity for the regularised RHS, for `n = k+1`. -/
lemma R_tele_succ (q a b c : ℂ) (N k m : ℕ) (hN : N = k+1+m)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0)
    (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0)
    (hcp : ∀ k : ℕ, 1 - c * (q^2)^(k+1) ≠ 0)
    (hap : ∀ k : ℕ, 1 - a * (q^2)^(k+1) ≠ 0) :
    σ2 q b N * FRr q a b c (N+2) (k+1) + σ1 q a b c N * FRr q a b c (N+1) (k+1) +
      σ0 q c N * FRr q a b c N (k+1) = GRr q a b c N (k+2) - GRr q a b c N (k+1) := by
  subst hN
  have hT1rel : (1 - (q^2)*(q^2)^(k+1))*(1 - b*(q^2)*(q^2)^(k+1))*(1 - c*(q^2)*(q^2)^(k+1)) *
      aR q a b c (k+2) = -((q^2)^2*((q^2)^(k+1))^3) * (b - a*(q^2)^(k+1)) *
      (c - a*(q^2)^(k+1)) * aR q a b c (k+1) :=
    aR_succ q a b c hb hc hp hbp hcp (k+1)
  have hv0 : 1 - a*(q^2)^(k+1)*(q^2)^(k+1+m+1) ≠ 0 := by
    have h := hap (2*k+m+2)
    have he : a*(q^2)^(2*k+m+2+1) = a*(q^2)^(k+1)*(q^2)^(k+1+m+1) := by
      rw [show 2*k+m+2+1 = (k+1)+(k+1+m+1) by ring, pow_add]; ring
    rwa [he] at h
  have hv : 1 - a*(q^2)^(k+1)*(q^2)^(k+1+m+2) ≠ 0 := by
    have h := hap (2*k+m+3)
    have he : a*(q^2)^(2*k+m+3+1) = a*(q^2)^(k+1)*(q^2)^(k+1+m+2) := by
      rw [show 2*k+m+3+1 = (k+1)+(k+1+m+2) by ring, pow_add]; ring
    rwa [he] at h
  obtain ⟨C, hC⟩ : ∃ C, RNotesQseries.qPoch (c*q^2) (q^2) (k+1+m) = C := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, RNotesQseries.qPochhammer (q^2) (m+1+1) = Q := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A,
      RNotesQseries.qPoch (a*(q^2)^(k+1)) (q^2) (k+1+m+2+1) = A := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, aR q a b c (k+1) = T := ⟨_, rfl⟩
  rw [hT] at hT1rel
  have hQ1 : RNotesQseries.qPochhammer (q^2) (m+1) = Q / (1 - (q^2)^(m+1+1)) := by
    have hs := RNotesQseries.qPochhammer_succ (q^2) (m+1)
    simp only [Nat.succ_eq_add_one] at hs
    rw [eq_div_iff (hp (m+1)), ← hQ]
    linear_combination -hs
  have hQ0 : RNotesQseries.qPochhammer (q^2) m =
      Q / ((1 - (q^2)^(m+1)) * (1 - (q^2)^(m+1+1))) := by
    have hs1 := RNotesQseries.qPochhammer_succ (q^2) (m+1)
    have hs0 := RNotesQseries.qPochhammer_succ (q^2) m
    simp only [Nat.succ_eq_add_one] at hs1 hs0
    rw [eq_div_iff (mul_ne_zero (hp m) (hp (m+1))), ← hQ]
    linear_combination -hs1 - (1 - (q^2)^(m+1+1)) * hs0
  have hA2 : RNotesQseries.qPoch (a*(q^2)^(k+1)) (q^2) (k+1+m+2) =
      A / (1 - a*(q^2)^(k+1)*(q^2)^(k+1+m+2)) := by
    have hs := RNotesQseries.qPoch_succ (a*(q^2)^(k+1)) (q^2) (k+1+m+2)
    simp only [Nat.succ_eq_add_one] at hs
    rw [eq_div_iff hv, ← hA]
    linear_combination -hs
  have hA1 : RNotesQseries.qPoch (a*(q^2)^(k+1)) (q^2) (k+1+m+1) =
      A / ((1 - a*(q^2)^(k+1)*(q^2)^(k+1+m+1)) * (1 - a*(q^2)^(k+1)*(q^2)^(k+1+m+2))) := by
    have e := RNotesQseries.qPoch_succ (a*(q^2)^(k+1)) (q^2) (k+1+m+1)
    simp only [Nat.succ_eq_add_one] at e
    rw [show k+1+m+1+1 = k+1+m+2 by omega] at e
    have hs := RNotesQseries.qPoch_succ (a*(q^2)^(k+1)) (q^2) (k+1+m+2)
    simp only [Nat.succ_eq_add_one] at hs
    rw [eq_div_iff (mul_ne_zero hv0 hv), ← hA]
    linear_combination -hs - (1 - a*(q^2)^(k+1)*(q^2)^(k+1+m+2)) * e
  have hD : RNotesQseries.qPoch (a*(q^2)^(k+2)) (q^2) (k+1+m+2) =
      A / (1 - a*(q^2)^(k+1)) := by
    have hs := qPoch_succ_front (a*(q^2)^(k+1)) (q^2) (k+1+m+2)
    rw [show a*(q^2)^(k+1)*q^2 = a*(q^2)^(k+2) by ring, hA] at hs
    rw [eq_div_iff (hap k), hs]
    ring
  have eF2 : FRr q a b c (k+1+m+2) (k+1) = C*T/(Q*A) * (1-a*((q^2)^(k+1))^2) *
      (1-c*q^2*(q^2)^(k+1)*(q^2)^m) * (1-c*(q^2)^2*(q^2)^(k+1)*(q^2)^m) := by
    rw [FRr, if_neg (show k + 1 ≠ 0 by omega), show k+1+m+2-(k+1) = m+1+1 by omega, hQ, hA,
      qPoch_add_two (c*q^2) (q^2) (k+1+m), hC, hT]
    ring
  have eF1 : FRr q a b c (k+1+m+1) (k+1) = C*T/(Q*A) * (1-a*((q^2)^(k+1))^2) *
      (1-c*q^2*(q^2)^(k+1)*(q^2)^m) * (1-(q^2)^2*(q^2)^m) *
      (1-a*(q^2)^2*((q^2)^(k+1))^2*(q^2)^m) := by
    rw [FRr, if_neg (show k + 1 ≠ 0 by omega), show k+1+m+1-(k+1) = m+1 by omega,
      show k+1+m+1+1 = k+1+m+2 by omega, hQ1, hA2,
      RNotesQseries.qPoch_succ (c*q^2) (q^2) (k+1+m), hC, hT,
      div_mul_div_comm, div_div_eq_mul_div]
    ring
  have eF0 : FRr q a b c (k+1+m) (k+1) = C*T/(Q*A) * (1-a*((q^2)^(k+1))^2) *
      (1-q^2*(q^2)^m) * (1-(q^2)^2*(q^2)^m) * (1-a*q^2*((q^2)^(k+1))^2*(q^2)^m) *
      (1-a*(q^2)^2*((q^2)^(k+1))^2*(q^2)^m) := by
    rw [FRr, if_neg (show k + 1 ≠ 0 by omega), show k+1+m-(k+1) = m by omega, hQ0, hA1, hC, hT,
      div_mul_div_comm, div_div_eq_mul_div]
    ring
  have eG2 : GRr q a b c (k+1+m) (k+2) = C*T/(Q*A) * ((q^2)^4*((q^2)^m)^2*((q^2)^(k+1))^3 *
      (1-c*q^2*(q^2)^(k+1)*(q^2)^m) * (1-(q^2)^2*(q^2)^m) * (1-a*(q^2)^(k+1)) *
      (b-a*(q^2)^(k+1)) * (c-a*(q^2)^(k+1))) := by
    rw [GRr, if_neg (show k + 2 ≠ 0 by omega), show k+1+m+2-(k+2) = m+1 by omega, hQ1, hD,
      RNotesQseries.qPoch_succ (c*q^2) (q^2) (k+1+m), hC,
      div_mul_div_comm, div_div_eq_mul_div]
    linear_combination (-(C*(1 - c*q^2*(q^2)^(k+1+m))) * (q^2)^(2*(m+1)) *
      ((1 - (q^2)^(m+1+1)) * (1 - a*(q^2)^(k+1))) / (Q*A)) * hT1rel
  have eG1 : GRr q a b c (k+1+m) (k+1) = C*T/(Q*A) * (-((q^2)^4*((q^2)^m)^2) *
      (1-c*q^2*(q^2)^(k+1)*(q^2)^m) * (1-(q^2)^(k+1)) * (1-b*(q^2)^(k+1)) *
      (1-c*(q^2)^(k+1)) * (1-a*(q^2)^2*((q^2)^(k+1))^2*(q^2)^m)) := by
    rw [GRr, if_neg (show k + 1 ≠ 0 by omega), show k+1+m+2-(k+1) = m+1+1 by omega, hQ, hA2,
      RNotesQseries.qPoch_succ (c*q^2) (q^2) (k+1+m), hC, hT,
      mul_div_assoc', div_div_eq_mul_div]
    ring
  rw [eF2, eF1, eF0, eG2, eG1]
  unfold σ0 σ1 σ2
  linear_combination R_tele_aux (q^2) ((q^2)^(k+1)) ((q^2)^m) T Q C A a b c

/-- Plain-variable core of `L_tele` (kernel `K_L`). -/
lemma L_tele_aux (p x y T T1 P a b c : ℂ) (hP : P ≠ 0)
    (h1 : 1 - p*y ≠ 0) (h2 : 1 - p^2*y ≠ 0)
    (hT : (1-p*x)*(1-b*p*x)*T1 = -(c-a*x)*p*x*T) :
    (1-p^2*x*y)*(1-b*p^2*x*y) * (T/(P*(1-p*y)*(1-p^2*y)))
      + (-(1+p)+(1+b+c)*(p^2*x*y) - a*(p^3*x^2*y^2)) * (T/(P*(1-p*y)))
      + p*(1-c*(p*x*y)) * (T/P)
    = -(p^2*y^2) * (1-p*x) * (1-b*p*x) * T1 / (P*(1-p*y))
      - -(p^4*y^2) * (1-x) * (1-b*x) * T / (P*(1-p*y)*(1-p^2*y)) := by
  field_simp
  linear_combination T * kernel_L p a b c x y + (p^2*y^2*(1-p^2*y)) * hT

/-- The telescoping identity for the LHS. -/
lemma L_tele (q a b c : ℂ) (N n : ℕ) (hn : n ≤ N)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0)
    (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0) :
    σ2 q b N * FL q a b c (N+2) n + σ1 q a b c N * FL q a b c (N+1) n +
      σ0 q c N * FL q a b c N n = GcertL q a b c N (n+1) - GcertL q a b c N n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hy1 : 1 - q^2*(q^2)^m ≠ 0 := by rw [← pow_succ']; exact hp m
  have hy2 : 1 - (q^2)^2*(q^2)^m ≠ 0 := by
    have e : (q^2)^2*(q^2)^m = (q^2)^(m+1+1) := by ring
    rw [e]; exact hp (m+1)
  have key := L_tele_aux (q^2) ((q^2)^n) ((q^2)^m) (tL q a b c n) (tL q a b c (n+1))
    (RNotesQseries.qPochhammer (q^2) m) a b c (qPochhammer_ne_zero q hp m) hy1 hy2
    (tL_succ q a b c hc hp hbp n)
  simp only [FL, GcertL, σ0, σ1, σ2]
  rw [show n + m + 2 - n = m + 1 + 1 by omega, show n + m + 1 - n = m + 1 by omega,
    show n + m - n = m by omega, show n + m + 2 - (n + 1) = m + 1 by omega,
    RNotesQseries.qPochhammer_succ (q^2) (m+1),
    RNotesQseries.qPochhammer_succ (q^2) m]
  have hq2 : ∀ k : ℕ, q^(k*2) = (q^2)^k := by
    intro k
    rw [show k*2 = 2*k by omega, pow_mul]
  have hq4 : ∀ k : ℕ, q^(k*4) = ((q^2)^k)^2 := by
    intro k
    rw [show k*4 = (k*2)*2 by ring, pow_mul, hq2 k]
  simp only [Nat.succ_eq_add_one, hq2, hq4] at *
  linear_combination key

/-- The telescoping identity for the regularised RHS, at `n = 0`. -/
lemma R_tele_zero (q a b c : ℂ) (N : ℕ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0) (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0)
    (hcp : ∀ k : ℕ, 1 - c * (q^2)^(k+1) ≠ 0) (hap : ∀ k : ℕ, 1 - a * (q^2)^(k+1) ≠ 0) :
    σ2 q b N * FRr q a b c (N+2) 0 + σ1 q a b c N * FRr q a b c (N+1) 0 +
      σ0 q c N * FRr q a b c N 0 = GRr q a b c N 1 - GRr q a b c N 0 := by
  have hpN1 : 1 - (q^2)^(N+1) ≠ 0 := hp N
  have hpN2 : 1 - (q^2)^(N+2) ≠ 0 := hp (N+1)
  have hv0 : 1 - a*q^2*(q^2)^N ≠ 0 := by
    have h := hap N; rwa [show a*(q^2)^(N+1) = a*q^2*(q^2)^N by ring] at h
  have hv1 : 1 - a*q^2*(q^2)^(N+1) ≠ 0 := by
    have h := hap (N+1); rwa [show a*(q^2)^(N+1+1) = a*q^2*(q^2)^(N+1) by ring] at h
  have haR0 : aR q a b c 0 = 1 := by simp [aR]
  have hR1 : (1 - q^2)*(1 - b*q^2)*(1 - c*q^2) * aR q a b c 1 = -((q^2)^2*(b-a)*(c-a)) := by
    have h := aR_succ q a b c hb hc hp hbp hcp 0
    simp only [zero_add, haR0] at h
    linear_combination h
  obtain ⟨C, hC⟩ : ∃ C, RNotesQseries.qPoch (c*q^2) (q^2) N = C := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, RNotesQseries.qPochhammer (q^2) (N+2) = Q := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, RNotesQseries.qPoch (a*q^2) (q^2) (N+2) = A := ⟨_, rfl⟩
  have hQ1 : RNotesQseries.qPochhammer (q^2) (N+1) = Q / (1 - (q^2)^(N+2)) := by
    rw [eq_div_iff hpN2, ← hQ, qPochhammer_eq_qPoch, qPochhammer_eq_qPoch,
      qPoch_add_two (q^2) (q^2) N, RNotesQseries.qPoch_succ (q^2) (q^2) N]
    ring
  have hQ0 : RNotesQseries.qPochhammer (q^2) N =
      Q / ((1 - (q^2)^(N+1)) * (1 - (q^2)^(N+2))) := by
    rw [eq_div_iff (mul_ne_zero hpN1 hpN2), ← hQ, qPochhammer_eq_qPoch, qPochhammer_eq_qPoch,
      qPoch_add_two (q^2) (q^2) N]
    ring
  have hA1 : RNotesQseries.qPoch (a*q^2) (q^2) (N+1) = A / (1 - a*q^2*(q^2)^(N+1)) := by
    rw [eq_div_iff hv1, ← hA, qPoch_add_two (a*q^2) (q^2) N,
      RNotesQseries.qPoch_succ (a*q^2) (q^2) N]
  have hA0 : RNotesQseries.qPoch (a*q^2) (q^2) N =
      A / ((1 - a*q^2*(q^2)^N) * (1 - a*q^2*(q^2)^(N+1))) := by
    rw [eq_div_iff (mul_ne_zero hv0 hv1), ← hA, qPoch_add_two (a*q^2) (q^2) N]
    ring
  have eF2 : FRr q a b c (N+2) 0 =
      C/(Q*A) * (1 - c*q^2*(q^2)^N) * (1 - c*q^2*(q^2)^(N+1)) := by
    rw [FRr, if_pos (show (0:ℕ) = 0 from rfl), qPoch_add_two (c*q^2) (q^2) N, hC, hQ, hA]
    ring
  have eF1 : FRr q a b c (N+1) 0 = C * (1 - c*q^2*(q^2)^N) * (1 - (q^2)^(N+2)) *
      (1 - a*q^2*(q^2)^(N+1)) / (Q*A) := by
    rw [FRr, if_pos (show (0:ℕ) = 0 from rfl), RNotesQseries.qPoch_succ (c*q^2) (q^2) N,
      hC, hQ1, hA1, div_mul_div_comm, div_div_eq_mul_div] <;> ring
  have eF0 : FRr q a b c N 0 = C * ((1 - (q^2)^(N+1)) * (1 - (q^2)^(N+2))) *
      ((1 - a*q^2*(q^2)^N) * (1 - a*q^2*(q^2)^(N+1))) / (Q*A) := by
    rw [FRr, if_pos (show (0:ℕ) = 0 from rfl), hC, hQ0, hA0, div_mul_div_comm,
      div_div_eq_mul_div] <;> ring
  have eG1 : GRr q a b c N 1 = C * (1 - c*q^2*(q^2)^N) * (q^2)^4 * ((q^2)^N)^2 *
      (b-a) * (c-a) * (1 - (q^2)^(N+2)) / (Q*A) := by
    rw [GRr, if_neg (show (1:ℕ) ≠ 0 by omega), show N + 2 - 1 = N + 1 by omega, pow_one, hQ1,
      hA, RNotesQseries.qPoch_succ (c*q^2) (q^2) N, hC, div_mul_eq_mul_div,
      div_div_eq_mul_div]
    linear_combination (-(C*(1 - c*q^2*(q^2)^N)) * (q^2)^(2*(N+1)) *
      (1 - (q^2)^(N+2)) / (Q*A)) * hR1
  have hG0 : GRr q a b c N 0 = 0 := by simp [GRr]
  rw [eF2, eF1, eF0, eG1, hG0]
  unfold σ0 σ1 σ2
  linear_combination R0_tele_aux (q^2) ((q^2)^N) 1 Q C A a b c

/-- The telescoping identity for the regularised RHS, for all `n ≤ N`. -/
lemma R_tele (q a b c : ℂ) (N n : ℕ) (hn : n ≤ N) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0) (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0)
    (hcp : ∀ k : ℕ, 1 - c * (q^2)^(k+1) ≠ 0) (hap : ∀ k : ℕ, 1 - a * (q^2)^(k+1) ≠ 0) :
    σ2 q b N * FRr q a b c (N+2) n + σ1 q a b c N * FRr q a b c (N+1) n +
      σ0 q c N * FRr q a b c N n = GRr q a b c N (n+1) - GRr q a b c N n := by
  cases n with
  | zero => exact R_tele_zero q a b c N hb hc hp hbp hcp hap
  | succ k => exact R_tele_succ q a b c N k (N - (k+1)) (by omega) hb hc hp hbp hcp hap

/-- The recurrence for the LHS. -/
lemma LS_rec (q a b c : ℂ) (N : ℕ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0)
    (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0) :
    σ2 q b N * LS q a b c (N+2) + σ1 q a b c N * LS q a b c (N+1) +
      σ0 q c N * LS q a b c N = 0 := by
  have htel : ∑ n ∈ Finset.range (N+1), (σ2 q b N * FL q a b c (N+2) n +
      σ1 q a b c N * FL q a b c (N+1) n + σ0 q c N * FL q a b c N n) =
      GcertL q a b c N (N+1) - GcertL q a b c N 0 := by
    rw [← Finset.sum_range_sub (GcertL q a b c N)]
    exact Finset.sum_congr rfl fun n hn =>
      L_tele q a b c N n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hb hc hp hbp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at htel
  have eL2 : LS q a b c (N+2) = ∑ n ∈ Finset.range (N+1), FL q a b c (N+2) n
      + FL q a b c (N+2) (N+1) + FL q a b c (N+2) (N+2) := by
    simp only [LS, Finset.sum_range_succ]
  have eL1 : LS q a b c (N+1) = ∑ n ∈ Finset.range (N+1), FL q a b c (N+1) n
      + FL q a b c (N+1) (N+1) := by
    simp only [LS, Finset.sum_range_succ]
  have hG0 : GcertL q a b c N 0 = 0 := by simp [GcertL]
  have hq0 : RNotesQseries.qPochhammer (q^2) 0 = 1 := by
    rw [qPochhammer_eq_prod_range, Finset.prod_range_zero]
  have hq1 : RNotesQseries.qPochhammer (q^2) 1 = 1 - q^2 := by
    rw [qPochhammer_eq_prod_range, Finset.prod_range_one, zero_add, pow_one]
  have hbd : σ2 q b N * (FL q a b c (N+2) (N+1) + FL q a b c (N+2) (N+2)) +
      σ1 q a b c N * FL q a b c (N+1) (N+1) + GcertL q a b c N (N+1) = 0 := by
    have h0 : (1:ℂ) - q^2 ≠ 0 := by
      have := hp 0; rwa [zero_add, pow_one] at this
    have e0 := mul_inv_cancel₀ h0
    have ht2 : (1 - q^2*(q^2)^(N+1)) * (1 - b*q^2*(q^2)^(N+1)) * tL q a b c (N+2) =
        -(c - a*(q^2)^(N+1)) * q^2 * (q^2)^(N+1) * tL q a b c (N+1) :=
      tL_succ q a b c hc hp hbp (N+1)
    simp only [FL, GcertL, σ1, σ2, Nat.sub_self, show N + 2 - (N+1) = 1 by omega, hq0, hq1]
    linear_combination ht2
      - (tL q a b c (N+1) * (-(1+q^2) + (1+b)*(q^2*(q^2)^(N+1)))) * e0
  have eL0 : LS q a b c N = ∑ n ∈ Finset.range (N+1), FL q a b c N n := rfl
  rw [eL2, eL1, eL0]
  linear_combination htel + hbd - hG0

/-- Boundary core; the residual polynomial is `kernel_R` at `y = 1/p`. -/
lemma R_bd_aux (p X a b c C1 B T T' F21 F22 F11 G : ℂ)
    (h1 : 1 - p ≠ 0) (h2 : 1 - a*X ≠ 0) (hB : B ≠ 0) (h3 : 1 - a*p*X^2 ≠ 0)
    (h4 : 1 - a*p^2*X^2 ≠ 0)
    (hT : (1-p*X)*(1-b*p*X)*(1-c*p*X) * T' = -(p^2*X^3)*(b-a*X)*(c-a*X)*T)
    (e21 : F21 = C1*(1-c*p*X)*(1-a*X^2)*T / ((1-p)*((1-a*X)*(B*(1-a*p*X^2)))))
    (e22 : F22 = C1*(1-c*p*X)*(1-a*p^2*X^2)*T' / (B*(1-a*p*X^2)*(1-a*p^2*X^2)))
    (e11 : F11 = C1*(1-a*X^2)*T / ((1-a*X)*B))
    (eG : G = -(C1*p^2*(1-X)*(1-b*X)*(1-c*X)*T) / ((1-p)*((1-a*X)*B))) :
    (1-p*X)*(1-b*p*X)*(F21+F22) + (-(1+p)+(1+b+c)*(p*X)-a*(p*X^2))*F11 + G = 0 := by
  have m21 : F21 * ((1-p)*((1-a*X)*(B*(1-a*p*X^2)))) = C1*(1-c*p*X)*(1-a*X^2)*T := by
    rw [e21]; exact div_mul_cancel₀ _ (mul_ne_zero h1 (mul_ne_zero h2 (mul_ne_zero hB h3)))
  have m22 : F22 * (B*(1-a*p*X^2)*(1-a*p^2*X^2)) = C1*(1-c*p*X)*(1-a*p^2*X^2)*T' := by
    rw [e22]; exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hB h3) h4)
  have m11 : F11 * ((1-a*X)*B) = C1*(1-a*X^2)*T := by
    rw [e11]; exact div_mul_cancel₀ _ (mul_ne_zero h2 hB)
  have mG : G * ((1-p)*((1-a*X)*B)) = -(C1*p^2*(1-X)*(1-b*X)*(1-c*X)*T) := by
    rw [eG]; exact div_mul_cancel₀ _ (mul_ne_zero h1 (mul_ne_zero h2 hB))
  have hD : (1-p)*(1-a*X)*B*(1-a*p*X^2)*(1-a*p^2*X^2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) hB) h3) h4
  have key : ((1-p*X)*(1-b*p*X)*(F21+F22) + (-(1+p)+(1+b+c)*(p*X)-a*(p*X^2))*F11 + G) *
      ((1-p)*(1-a*X)*B*(1-a*p*X^2)*(1-a*p^2*X^2)) = 0 := by
    linear_combination ((1-p*X)*(1-b*p*X)*(1-a*p^2*X^2)) * m21
      + ((1-p*X)*(1-b*p*X)*(1-p)*(1-a*X)) * m22
      + ((-(1+p)+(1+b+c)*(p*X)-a*(p*X^2))*(1-p)*(1-a*p*X^2)*(1-a*p^2*X^2)) * m11
      + ((1-a*p*X^2)*(1-a*p^2*X^2)) * mG + ((1-p)*(1-a*X)*C1*(1-a*p^2*X^2)) * hT
  exact (mul_eq_zero.mp key).resolve_right hD

/-- The boundary identity for the regularised RHS. -/
lemma R_bd (q a b c : ℂ) (N : ℕ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0) (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0)
    (hcp : ∀ k : ℕ, 1 - c * (q^2)^(k+1) ≠ 0) (hap : ∀ k : ℕ, 1 - a * (q^2)^(k+1) ≠ 0) :
    σ2 q b N * (FRr q a b c (N+2) (N+1) + FRr q a b c (N+2) (N+2)) +
      σ1 q a b c N * FRr q a b c (N+1) (N+1) + GRr q a b c N (N+1) = 0 := by
  have hq1 : RNotesQseries.qPochhammer (q^2) 1 = 1 - q^2 := by
    rw [qPochhammer_eq_prod_range, Finset.prod_range_one, zero_add, pow_one]
  have h1 : (1:ℂ) - q^2 ≠ 0 := by have := hp 0; rwa [zero_add, pow_one] at this
  have h3 : 1 - a*q^2*((q^2)^(N+1))^2 ≠ 0 := by
    have h := hap (2*N+2); rwa [show a*(q^2)^(2*N+2+1) = a*q^2*((q^2)^(N+1))^2 by ring] at h
  have h4 : 1 - a*(q^2)^2*((q^2)^(N+1))^2 ≠ 0 := by
    have h := hap (2*N+3); rwa [show a*(q^2)^(2*N+3+1) = a*(q^2)^2*((q^2)^(N+1))^2 by ring] at h
  have hv : 1 - a*(q^2)^(N+2)*(q^2)^N ≠ 0 := by
    have h := hap (2*N+1); rwa [show a*(q^2)^(2*N+1+1) = a*(q^2)^(N+2)*(q^2)^N by ring] at h
  obtain ⟨C, hC⟩ : ∃ C, RNotesQseries.qPoch (c*q^2) (q^2) N = C := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, RNotesQseries.qPoch (a*(q^2)^(N+2)) (q^2) N = B := ⟨_, rfl⟩
  have hB0 : B ≠ 0 := by rw [← hB]; exact qPoch_apow_ne_zero q a hap (N+2) (by omega) N
  have key := R_bd_aux (q^2) ((q^2)^(N+1)) a b c (C*(1-c*q^2*(q^2)^N))
    (B*(1-a*(q^2)^(N+2)*(q^2)^N)) (aR q a b c (N+1)) (aR q a b c (N+2))
    (FRr q a b c (N+2) (N+1)) (FRr q a b c (N+2) (N+2)) (FRr q a b c (N+1) (N+1))
    (GRr q a b c N (N+1)) h1 (hap N) (mul_ne_zero hB0 hv) h3 h4
    (aR_succ q a b c hb hc hp hbp hcp (N+1))
    (by rw [FRr, if_neg (show N + 1 ≠ 0 by omega), show N + 2 - (N + 1) = 1 by omega, hq1,
          qPoch_add_two (c*q^2) (q^2) N, hC, qPoch_succ_front (a*(q^2)^(N+1)) (q^2) (N+2),
          show a*(q^2)^(N+1)*q^2 = a*(q^2)^(N+2) by ring,
          qPoch_add_two (a*(q^2)^(N+2)) (q^2) N, hB] <;> ring)
    (by rw [FRr, if_neg (show N + 2 ≠ 0 by omega), Nat.sub_self,
          RNotesQseries.qPochhammer_zero, qPoch_add_two (c*q^2) (q^2) N, hC,
          RNotesQseries.qPoch_succ (a*(q^2)^(N+2)) (q^2) (N+2),
          qPoch_add_two (a*(q^2)^(N+2)) (q^2) N, hB] <;> ring)
    (by rw [FRr, if_neg (show N + 1 ≠ 0 by omega), Nat.sub_self,
          RNotesQseries.qPochhammer_zero, RNotesQseries.qPoch_succ (c*q^2) (q^2) N,
          hC, qPoch_succ_front (a*(q^2)^(N+1)) (q^2) (N+1),
          show a*(q^2)^(N+1)*q^2 = a*(q^2)^(N+2) by ring,
          RNotesQseries.qPoch_succ (a*(q^2)^(N+2)) (q^2) N, hB] <;> ring)
    (by rw [GRr, if_neg (show N + 1 ≠ 0 by omega), show N + 2 - (N + 1) = 1 by omega, hq1,
          show N + 2 = N + 1 + 1 by omega, qPoch_succ_front (a*(q^2)^(N+1)) (q^2) (N+1),
          show a*(q^2)^(N+1)*q^2 = a*(q^2)^(N+2) by ring,
          RNotesQseries.qPoch_succ (a*(q^2)^(N+2)) (q^2) N, hB,
          RNotesQseries.qPoch_succ (c*q^2) (q^2) N, hC] <;> ring)
  unfold σ1 σ2
  linear_combination key

/-- The recurrence for the regularised RHS. -/
lemma RSr_rec (q a b c : ℂ) (N : ℕ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0) (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0)
    (hcp : ∀ k : ℕ, 1 - c * (q^2)^(k+1) ≠ 0) (hap : ∀ k : ℕ, 1 - a * (q^2)^(k+1) ≠ 0) :
    σ2 q b N * RSr q a b c (N+2) + σ1 q a b c N * RSr q a b c (N+1) +
      σ0 q c N * RSr q a b c N = 0 := by
  have htel : ∑ n ∈ Finset.range (N+1), (σ2 q b N * FRr q a b c (N+2) n +
      σ1 q a b c N * FRr q a b c (N+1) n + σ0 q c N * FRr q a b c N n) =
      GRr q a b c N (N+1) - GRr q a b c N 0 := by
    rw [← Finset.sum_range_sub (GRr q a b c N)]
    exact Finset.sum_congr rfl fun n hn =>
      R_tele q a b c N n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hb hc hp hbp hcp hap
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at htel
  have eR2 : RSr q a b c (N+2) = ∑ n ∈ Finset.range (N+1), FRr q a b c (N+2) n
      + FRr q a b c (N+2) (N+1) + FRr q a b c (N+2) (N+2) := by
    simp only [RSr, Finset.sum_range_succ]
  have eR1 : RSr q a b c (N+1) = ∑ n ∈ Finset.range (N+1), FRr q a b c (N+1) n
      + FRr q a b c (N+1) (N+1) := by
    simp only [RSr, Finset.sum_range_succ]
  have hG0 : GRr q a b c N 0 = 0 := by simp [GRr]
  have hbd := R_bd q a b c N hb hc hp hbp hcp hap
  have eR0 : RSr q a b c N = ∑ n ∈ Finset.range (N+1), FRr q a b c N n := rfl
  rw [eR2, eR1, eR0]
  linear_combination htel + hbd - hG0

/-- Algebraic core of the `N = 1` base case. -/
lemma base1_aux (p a b c T1 A1 L R : ℂ) (h0 : 1 - p ≠ 0) (hb0 : 1 - b*p ≠ 0)
    (hc0 : 1 - c*p ≠ 0) (ha0 : 1 - a*p ≠ 0) (ha1 : 1 - a*p^2 ≠ 0)
    (ht : (1-p)*(1-b*p)*T1 = -(c-a)*p)
    (hA : (1-p)*(1-b*p)*(1-c*p)*A1 = -(p^2*(b-a)*(c-a)))
    (eL : L = 1/(1-p) + T1)
    (eR : R = (1-c*p)/((1-p)*(1-a*p)) + (1-c*p)*(1-a*p^2)*A1/((1-a*p)*(1-a*p^2))) :
    L = R := by
  have mL : L*(1-p) = 1 + T1*(1-p) := by rw [eL, add_mul, one_div, inv_mul_cancel₀ h0]
  have m1 : (1-c*p)/((1-p)*(1-a*p)) * ((1-p)*(1-a*p)) = 1-c*p :=
    div_mul_cancel₀ _ (mul_ne_zero h0 ha0)
  have m2 : (1-c*p)*(1-a*p^2)*A1/((1-a*p)*(1-a*p^2)) * ((1-a*p)*(1-a*p^2)) =
      (1-c*p)*(1-a*p^2)*A1 := div_mul_cancel₀ _ (mul_ne_zero ha0 ha1)
  have hK : (1-p)*(1-b*p)*(1-c*p)*(1-a*p)*(1-a*p^2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 hb0) hc0) ha0) ha1
  have key : (L - R) * ((1-p)*(1-b*p)*(1-c*p)*(1-a*p)*(1-a*p^2)) = 0 := by
    linear_combination (-((1-p)*(1-b*p)*(1-c*p)*(1-a*p)*(1-a*p^2))) * eR
      + ((1-b*p)*(1-c*p)*(1-a*p)*(1-a*p^2)) * mL - ((1-b*p)*(1-c*p)*(1-a*p^2)) * m1
      - ((1-p)*(1-b*p)*(1-c*p)) * m2 + ((1-c*p)*(1-a*p)*(1-a*p^2)) * ht
      - ((1-c*p)*(1-a*p^2)) * hA
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hK)

/-- The regularised CCL master identity (43R). -/
theorem finite_CCL_master_identity_reg (q a b c : ℂ) (N : ℕ)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0)
    (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0)
    (hcp : ∀ k : ℕ, 1 - c * (q^2)^(k+1) ≠ 0)
    (hap : ∀ k : ℕ, 1 - a * (q^2)^(k+1) ≠ 0) :
    LS q a b c N = RSr q a b c N := by
  have hq1 : RNotesQseries.qPochhammer (q^2) 1 = 1 - q^2 := by
    rw [qPochhammer_eq_prod_range, Finset.prod_range_one, zero_add, pow_one]
  have qp1 : ∀ z : ℂ, RNotesQseries.qPoch z (q^2) 1 = 1 - z := fun z => by
    rw [qPoch_eq_prod, Finset.prod_range_one]; ring
  have qp2 : ∀ z : ℂ, RNotesQseries.qPoch z (q^2) (1+1) = (1 - z) * (1 - z*q^2) :=
    fun z => by rw [qPoch_eq_prod, Finset.prod_range_succ, Finset.prod_range_one]; ring
  have ht0 : tL q a b c 0 = 1 := by simp [tL]
  have hR0 : aR q a b c 0 = 1 := by simp [aR]
  have base0 : LS q a b c 0 = RSr q a b c 0 := by simp [LS, RSr, FL, FRr, tL]
  have base1 : LS q a b c 1 = RSr q a b c 1 := by
    have ht := tL_succ q a b c hc hp hbp 0
    have hA := aR_succ q a b c hb hc hp hbp hcp 0
    simp only [zero_add, ht0, hR0] at ht hA
    have h0 : (1:ℂ) - q^2 ≠ 0 := by have := hp 0; rwa [zero_add, pow_one] at this
    have hb0 : 1 - b*q^2 ≠ 0 := by have := hbp 0; rwa [zero_add, pow_one] at this
    have hc0 : 1 - c*q^2 ≠ 0 := by have := hcp 0; rwa [zero_add, pow_one] at this
    have ha0 : 1 - a*q^2 ≠ 0 := by have := hap 0; rwa [zero_add, pow_one] at this
    exact base1_aux (q^2) a b c (tL q a b c 1) (aR q a b c 1) (LS q a b c 1) (RSr q a b c 1)
      h0 hb0 hc0 ha0 (hap 1) (by linear_combination ht) (by linear_combination hA)
      (by rw [LS, Finset.sum_range_succ, Finset.sum_range_one, FL, FL, Nat.sub_zero,
            Nat.sub_self, hq1, RNotesQseries.qPochhammer_zero, ht0] <;> ring)
      (by rw [RSr, Finset.sum_range_succ, Finset.sum_range_one, FRr, FRr,
            if_pos (show (0:ℕ) = 0 from rfl), if_neg (show (1:ℕ) ≠ 0 by omega), Nat.sub_self,
            hq1, RNotesQseries.qPochhammer_zero, qp1, qp1, qp2] <;> ring)
  have hstep : ∀ n, LS q a b c n = RSr q a b c n ∧ LS q a b c (n+1) = RSr q a b c (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨base0, base1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hL := LS_rec q a b c n hb hc hp hbp
      have hR := RSr_rec q a b c n hb hc hp hbp hcp hap
      rw [ih.1, ih.2] at hL
      have h : σ2 q b n * (LS q a b c (n+2) - RSr q a b c (n+2)) = 0 := by
        linear_combination hL - hR
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sigma2_ne_zero q b hp hbp n))
  exact (hstep N).1

/-- `FR N n = FRr N n` for `n ≤ N` (43.17). -/
lemma FR_eq_FRr (q a b c : ℂ) (N n : ℕ) (hn : n ≤ N)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0)
    (ha1 : 1 - a ≠ 0)
    (hap : ∀ k : ℕ, 1 - a * (q^2)^(k+1) ≠ 0) :
    FR q a b c N n = FRr q a b c N n := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · rw [FR, FRr, if_pos rfl, aH]
    simp only [RNotesQseries.qPoch_zero, Nat.sub_zero]
    have hR0 : aR q a b c 0 = 1 := by simp [aR]
    rw [hR0]
    have hs := qPoch_succ_front a (q^2) N
    rw [hs]
    have hQ : RNotesQseries.qPochhammer (q^2) N ≠ 0 := qPochhammer_ne_zero q hp N
    have hA : RNotesQseries.qPoch (a*(q^2)) (q^2) N ≠ 0 := by
      have h := qPoch_apow_ne_zero q a hap 1 (by omega) N
      simpa using h
    field_simp [hQ, hA]
    ring
  · rw [FR, FRr, if_neg (Nat.ne_of_gt hnpos), aH]
    have hs := qPoch_add a (q^2) n (N+1)
    rw [show N+n+1 = n+(N+1) by omega, hs]
    have hAn : RNotesQseries.qPoch a (q^2) n ≠ 0 := by
      rw [qPoch_eq_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simpa using ha1
      · have h := hap (j-1)
        rwa [show a * (q^2)^(j-1+1) = a * (q^2)^j by
          rw [Nat.sub_add_cancel (by omega)]] at h
    have hQ : RNotesQseries.qPochhammer (q^2) (N-n) ≠ 0 := qPochhammer_ne_zero q hp (N-n)
    have hA : RNotesQseries.qPoch (a*(q^2)^n) (q^2) (N+1) ≠ 0 :=
      qPoch_apow_ne_zero q a hap n (by omega) (N+1)
    field_simp [hAn, hQ, hA]

/-- `RS N = RSr N` (43.17). -/
lemma RS_eq_RSr (q a b c : ℂ) (N : ℕ)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0)
    (ha1 : 1 - a ≠ 0)
    (hap : ∀ k : ℕ, 1 - a * (q^2)^(k+1) ≠ 0) :
    RS q a b c N = RSr q a b c N := by
  rw [RS, RSr]
  apply Finset.sum_congr rfl
  intro n hn
  exact FR_eq_FRr q a b c N n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hp ha1 hap

/-- The non-regularised CCL master identity (43.18). -/
theorem finite_CCL_master_identity (q a b c : ℂ) (N : ℕ)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hp : ∀ k : ℕ, 1 - (q^2)^(k+1) ≠ 0)
    (hbp : ∀ k : ℕ, 1 - b * (q^2)^(k+1) ≠ 0)
    (hcp : ∀ k : ℕ, 1 - c * (q^2)^(k+1) ≠ 0)
    (hap : ∀ k : ℕ, 1 - a * (q^2)^(k+1) ≠ 0)
    (ha1 : 1 - a ≠ 0) :
    LS q a b c N = RS q a b c N := by
  rw [RS_eq_RSr q a b c N hp ha1 hap]
  exact finite_CCL_master_identity_reg q a b c N hb hc hp hbp hcp hap

end
end RamanujanLostNotebook.PartI


