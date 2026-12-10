-- Prove2me | Definitions.hex_9e.hex_10.Def_RNotes_P2M_PartI_cubic_cf_gauss_r2
-- name    : RNotes_P2M_PartI_cubic_cf_gauss_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T01:23:16.233912+00:00
-- url     : https://prove2.me/theorems/9e10aa3e-febd-53bf-8dd1-903c9c8ed643
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_gauss
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_gauss` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 61 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_gauss of the rnote repository at 702b352d.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Gaussian polynomials and the Hirschhorn finite polynomial `P_N`.

We use the recursive definition of the Gaussian polynomial
`\binom{M}{j}_Q`, together with the exceptional extension
`\binom{M}{j}_Q^*` (equal to 1 at `(M,j)=(-1,0)`, 0 for other negative
`M`).  The exponent `E(s,t,u)=Δ(s+t)+su+tu+u^2` and the coefficient
`c_N(s,t,u;Q)` are defined as in Hirschhorn's work.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators

noncomputable section

/-- The Gaussian polynomial `\binom{M}{j}_Q`, defined recursively by
`\binom{M+1}{j+1}_Q = \binom{M}{j}_Q + Q^{j+1}\binom{M}{j+1}_Q`. -/
def qGauss (Q : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | M+1, j+1 => qGauss Q M j + Q^(j+1) * qGauss Q M (j+1)

@[simp] theorem qGauss_zero_zero (Q : ℂ) : qGauss Q 0 0 = 1 := rfl
@[simp] theorem qGauss_zero_succ (Q : ℂ) (j : ℕ) : qGauss Q 0 (j+1) = 0 := rfl
@[simp] theorem qGauss_succ_zero (Q : ℂ) (M : ℕ) : qGauss Q (M+1) 0 = 1 := rfl
theorem qGauss_pascal (Q : ℂ) (M j : ℕ) :
    qGauss Q (M+1) (j+1) = qGauss Q M j + Q^(j+1) * qGauss Q M (j+1) := rfl

theorem qGauss_eq_zero_of_lt (Q : ℂ) : ∀ M j : ℕ, M < j → qGauss Q M j = 0 := by
  intro M
  induction M with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ j => simp
  | succ M ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      simp only [qGauss]
      have h1 : M < j := by omega
      have h2 : M < j + 1 := by omega
      rw [ih j h1, ih (j+1) h2]
      ring

theorem qGauss_self (Q : ℂ) (n : ℕ) : qGauss Q n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qGauss_pascal, ih]
    have h : qGauss Q n (n+1) = 0 := qGauss_eq_zero_of_lt Q n (n+1) (by omega)
    rw [h]
    ring

/-- The exceptional extension of the Gaussian polynomial: `\binom{-1}{0}^*=1`,
`\binom{M}{j}^*=0` for `M<0, (M,j)\ne(-1,0)`, and the usual value for `M>=0`. -/
def qGaussStar (Q : ℂ) (M : ℤ) (j : ℕ) : ℂ :=
  if h : 0 ≤ M then qGauss Q M.toNat j
  else if M = -1 ∧ j = 0 then 1 else 0

@[simp] theorem qGaussStar_of_nonneg (Q : ℂ) (M : ℕ) (j : ℕ) :
    qGaussStar Q (M : ℤ) j = qGauss Q M j := by
  simp [qGaussStar]

theorem qGaussStar_self (Q : ℂ) (n : ℕ) : qGaussStar Q (n : ℤ) n = 1 := by
  rw [qGaussStar_of_nonneg, qGauss_self]

@[simp] theorem qGaussStar_nat_zero (Q : ℂ) (n : ℕ) : qGaussStar Q (n : ℤ) 0 = 1 := by
  rw [qGaussStar_of_nonneg]
  induction n with
  | zero => simp
  | succ n ih => simp

@[simp] theorem qGaussStar_zero_zero (Q : ℂ) : qGaussStar Q (0:ℤ) 0 = 1 := by
  have h := qGaussStar_nat_zero Q 0
  rwa [Nat.cast_zero] at h

@[simp] theorem qGaussStar_zero_one (Q : ℂ) : qGaussStar Q (0:ℤ) 1 = 0 := by
  simp [qGaussStar, qGauss]

@[simp] theorem qGaussStar_one_zero (Q : ℂ) : qGaussStar Q (1:ℤ) 0 = 1 := by
  have h := qGaussStar_nat_zero Q 1
  rwa [Nat.cast_one] at h

@[simp] theorem qGaussStar_two_zero (Q : ℂ) : qGaussStar Q (2:ℤ) 0 = 1 := by
  have h := qGaussStar_nat_zero Q 2
  rwa [Nat.cast_ofNat] at h

@[simp] theorem qGaussStar_one_one (Q : ℂ) : qGaussStar Q (1:ℤ) 1 = 1 := by
  have h := qGaussStar_self Q 1
  rwa [Nat.cast_one] at h

@[simp] theorem qGaussStar_neg_one_zero (Q : ℂ) : qGaussStar Q (-1) 0 = 1 := by
  simp [qGaussStar]

theorem qGaussStar_eq_zero_of_neg (Q : ℂ) {M : ℤ} (hM : M < 0) {j : ℕ}
    (hj : ¬(M = -1 ∧ j = 0)) : qGaussStar Q M j = 0 := by
  simp only [qGaussStar]
  rw [dif_neg (not_le.mpr hM), if_neg hj]

theorem qGaussStar_eq_zero_of_neg' (Q : ℂ) {M : ℤ} (hM : M < 0) {j : ℕ}
    (hj : M ≠ -1 ∨ j ≠ 0) : qGaussStar Q M j = 0 := by
  apply qGaussStar_eq_zero_of_neg Q hM
  tauto

theorem qGaussStar_eq_zero_of_lt (Q : ℂ) {M : ℤ} {j : ℕ} (h : M < 0)
    (hj : j ≠ 0) : qGaussStar Q M j = 0 := by
  exact qGaussStar_eq_zero_of_neg' Q h (Or.inr hj)

theorem qGaussStar_eq_zero_of_nat_lt (Q : ℂ) {M j : ℕ} (h : M < j) :
    qGaussStar Q (M : ℤ) j = 0 := by
  rw [qGaussStar_of_nonneg]
  exact qGauss_eq_zero_of_lt Q M j h

/-- The starred q-Pascal identity, for `M >= 0` (the only range needed below). -/
theorem qGaussStar_pascal (Q : ℂ) {M : ℤ} (hM : 0 ≤ M) (j : ℕ) :
    qGaussStar Q (M+1) j =
      (if j = 0 then 0 else qGaussStar Q M (j-1)) + Q^j * qGaussStar Q M j := by
  have hM1 : 0 ≤ M + 1 := by omega
  have hcast : (M+1).toNat = M.toNat + 1 := by
    have h1 : ((M+1).toNat : ℤ) = M + 1 := Int.toNat_of_nonneg hM1
    have h2 : (M.toNat : ℤ) = M := Int.toNat_of_nonneg hM
    omega
  simp only [qGaussStar, dif_pos hM1, dif_pos hM]
  rw [hcast]
  cases j with
  | zero =>
    cases M.toNat with
    | zero => simp
    | succ k => simp
  | succ j =>
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    rw [qGauss_pascal]

/-- `Δ(v)=v(v+1)/2`. -/
def Delta (v : ℕ) : ℕ := v * (v + 1) / 2

/-- The exponent `E(s,t,u)=Δ(s+t)+su+tu+u^2`. -/
def E (s t u : ℕ) : ℕ := Delta (s+t) + s*u + t*u + u*u

/-- The coefficient `c_N(s,t,u;Q)`. -/
def cN (Q : ℂ) (N s t u : ℕ) : ℂ :=
  qGaussStar Q ((N : ℤ) + 1 - (s : ℤ) - (t : ℤ) - (u : ℤ)) u *
  qGaussStar Q ((((N + 1) / 2 : ℕ) : ℤ) - (t : ℤ) - (u : ℤ)) s *
  qGaussStar Q (((N / 2 : ℕ) : ℤ) - (s : ℤ) - (u : ℤ)) t

/-- The Hirschhorn finite polynomial `P_N(a,b,λ;Q)`. -/
def Pfin (Q : ℂ) (a b lam : ℂ) (N : ℕ) : ℂ :=
  (Finset.range ((N+1)/2 + 1)).sum (fun s =>
    (Finset.range ((N+1)/2 + 1)).sum (fun t =>
      (Finset.range ((N+1)/2 + 1)).sum (fun u =>
        if s + t + u ≤ (N+1)/2 then
          a^s * b^t * lam^u * Q^(E s t u) * cN Q N s t u else 0)))

/-- The first summand in the recurrence for `P_N`. -/
def R1 (Q a b lam : ℂ) (N s t u : ℕ) : ℂ :=
  if s + t + u ≤ N/2 then a^s * b^t * lam^u * Q^(s+u+E s t u) * cN Q (N-1) t s u else 0

/-- The second summand in the recurrence for `P_N`. -/
def R2 (Q a b lam : ℂ) (N s t u : ℕ) : ℂ :=
  (if 1 ≤ s ∧ s + t + u ≤ (N+1)/2 then a^s * b^t * lam^u * Q^(E s t u + u) * cN Q (N-2) (s-1) t u else 0)
  + (if 1 ≤ u ∧ s + t + u ≤ (N+1)/2 then a^s * b^t * lam^u * Q^(E s t u) * cN Q (N-2) s t (u-1) else 0)

/-! ## Exponent arithmetic -/

theorem Delta_add_one (v : ℕ) : Delta (v+1) = Delta v + v + 1 := by
  unfold Delta
  have h : (v+1)*(v+2) = v*(v+1) + 2*(v+1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  omega

theorem E_swap (s t u : ℕ) : E t s u = E s t u := by
  unfold E
  rw [Nat.add_comm t s]
  ring

theorem E_shift_s {s t u : ℕ} (hs : 0 < s) :
    s + t + u + E (s-1) t u = E s t u := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  unfold E Delta
  have h : (s' + 1 + t) * (s' + 1 + t + 1) = (s' + t) * (s' + t + 1) + 2 * (s' + t + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  ring

theorem E_shift_u {s t u : ℕ} (hu : 0 < u) :
    s + t + 2*u - 1 + E s t (u-1) = E s t u := by
  obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  unfold E
  have h : s + t + 2 * (u' + 1) - 1 = s + t + 2 * u' + 1 := by omega
  rw [h]
  ring

/-! ## Floor-half parity bookkeeping -/

theorem floor_half_even {N : ℕ} (h : N % 2 = 0) : (N+1)/2 = N/2 := by
  omega

theorem floor_half_odd {N : ℕ} (h : N % 2 = 1) : (N+1)/2 = N/2 + 1 := by
  omega

theorem floor_half_pred_even {N : ℕ} (h : N % 2 = 0) (hN : 0 < N) :
    N/2 = (N-1)/2 + 1 := by
  omega

theorem floor_half_pred_odd {N : ℕ} (h : N % 2 = 1) : N/2 = (N-1)/2 := by
  omega

theorem floor_half_succ_pred_even {N : ℕ} (h : N % 2 = 0) (hN : 0 < N) :
    (N-1)/2 + 1 = (N+1)/2 := by
  omega

theorem floor_half_succ_pred_odd {N : ℕ} (h : N % 2 = 1) :
    (N-1)/2 + 1 = (N+1)/2 := by
  omega

theorem floor_half_subtwo_even {N : ℕ} (h : N % 2 = 0) : (N-2)/2 = N/2 - 1 := by
  omega

theorem floor_half_subtwo_odd {N : ℕ} (h : N % 2 = 1) : (N-2)/2 = N/2 - 1 := by
  omega

theorem floor_half_subtwo_add_one {N : ℕ} (hN : 2 ≤ N) : (N-2)/2 + 1 = N/2 := by
  omega

theorem floor_half_pred_add_one {N : ℕ} (hN : 1 ≤ N) : (N-1)/2 + 1 = (N+1)/2 := by
  omega

theorem qGaussStar_ne_zero_cases (Q : ℂ) {M : ℤ} {j : ℕ}
    (h : qGaussStar Q M j ≠ 0) :
    (0 ≤ M ∧ j ≤ M.toNat) ∨ (M = -1 ∧ j = 0) := by
  by_cases hM : 0 ≤ M
  · left
    refine ⟨hM, ?_⟩
    by_contra hj
    apply h
    simp only [qGaussStar, dif_pos hM]
    exact qGauss_eq_zero_of_lt Q _ _ (not_le.mp hj)
  · right
    by_contra hj
    apply h
    exact qGaussStar_eq_zero_of_neg Q (not_le.mp hM) hj

/-! ## Support of `c_N` -/

theorem cN_support (Q : ℂ) (N s t u : ℕ) (h : cN Q N s t u ≠ 0) :
    s + t + u ≤ (N+1)/2 := by
  have hA : qGaussStar Q ((N:ℤ) + 1 - (s:ℤ) - (t:ℤ) - (u:ℤ)) u ≠ 0 := by
    intro hz
    apply h
    rw [cN, hz]
    ring
  have hB : qGaussStar Q ((((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - (u:ℤ)) s ≠ 0 := by
    intro hz
    apply h
    rw [cN, hz]
    ring
  have hC : qGaussStar Q (((N/2 : ℕ) : ℤ) - (s:ℤ) - (u:ℤ)) t ≠ 0 := by
    intro hz
    apply h
    rw [cN, hz]
    ring
  rcases qGaussStar_ne_zero_cases Q hB with ⟨hBnn, hBs⟩ | ⟨hBneg, hBs0⟩
  · have hBs' : (s:ℤ) + (t:ℤ) + (u:ℤ) ≤ ((N+1)/2 : ℕ) := by
      have h1 : (s:ℤ) ≤ ((((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - (u:ℤ)) := by
        have h2 : (s:ℤ) ≤ ((((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - (u:ℤ)).toNat := by
          exact_mod_cast hBs
        rwa [Int.toNat_of_nonneg hBnn] at h2
      omega
    exact_mod_cast hBs'
  · subst hBs0
    simp only [Nat.cast_zero, sub_zero] at hC
    rcases qGaussStar_ne_zero_cases Q hC with ⟨hCnn, hCt⟩ | ⟨hCneg, hCt0⟩
    · have hCt' : (t:ℤ) + (u:ℤ) ≤ (N/2 : ℕ) := by
        have h1 : (t:ℤ) ≤ (((N/2 : ℕ) : ℤ) - (u:ℤ)) := by
          have h2 : (t:ℤ) ≤ (((N/2 : ℕ) : ℤ) - (u:ℤ)).toNat := by
            exact_mod_cast hCt
          rwa [Int.toNat_of_nonneg hCnn] at h2
        omega
      omega
    · subst hCt0
      simp only [Nat.cast_zero, sub_zero] at hA
      have hu : u = (N+1)/2 + 1 := by omega
      have hAeq : ((N:ℤ) + 1 - (u:ℤ)) = ((N/2 : ℕ) : ℤ) := by omega
      have hlt : N/2 < u := by omega
      have hzA : qGaussStar Q ((N:ℤ) + 1 - (u:ℤ)) u = 0 := by
        rw [hAeq]
        exact qGaussStar_eq_zero_of_nat_lt Q hlt
      exact False.elim (hA hzA)

/-! ## Expansions of `c_N` at shifted indices -/

theorem cN_pred_expand (Q : ℂ) (N s t u : ℕ) (hN : 2 ≤ N) (hs : 1 ≤ s) :
    cN Q (N-2) (s-1) t u =
      qGaussStar Q ((N:ℤ) - (s:ℤ) - (t:ℤ) - (u:ℤ)) u *
      qGaussStar Q ((((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - (u:ℤ) - 1) (s-1) *
      qGaussStar Q (((N/2 : ℕ) : ℤ) - (s:ℤ) - (u:ℤ)) t := by
  simp only [cN]
  have hA : ((N-2:ℕ):ℤ) + 1 - ((s-1:ℕ):ℤ) - (t:ℤ) - (u:ℤ) =
      (N:ℤ) - (s:ℤ) - (t:ℤ) - (u:ℤ) := by omega
  have hB : ((((N-2:ℕ)+1)/2:ℕ):ℤ) - (t:ℤ) - (u:ℤ) =
      (((N+1)/2:ℕ):ℤ) - (t:ℤ) - (u:ℤ) - 1 := by
    have hp : (N-1)/2 + 1 = (N+1)/2 := floor_half_pred_add_one (by omega)
    omega
  have hC : (((N-2:ℕ)/2:ℕ):ℤ) - ((s-1:ℕ):ℤ) - (u:ℤ) =
      ((N/2:ℕ):ℤ) - (s:ℤ) - (u:ℤ) := by
    have hsub : (N-2)/2 + 1 = N/2 := floor_half_subtwo_add_one hN
    omega
  rw [hA, hB, hC]

theorem cN_pred_expand' (Q : ℂ) (N s t u : ℕ) (hN : 1 ≤ N) :
    cN Q (N-1) t s u =
      qGaussStar Q ((N:ℤ) - (s:ℤ) - (t:ℤ) - (u:ℤ)) u *
      qGaussStar Q (((N/2 : ℕ) : ℤ) - (s:ℤ) - (u:ℤ)) t *
      qGaussStar Q ((((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - (u:ℤ) - 1) s := by
  simp only [cN]
  have hA : ((N-1:ℕ):ℤ) + 1 - (t:ℤ) - (s:ℤ) - (u:ℤ) =
      (N:ℤ) - (s:ℤ) - (t:ℤ) - (u:ℤ) := by omega
  have hB : ((((N-1:ℕ)+1)/2:ℕ):ℤ) - (s:ℤ) - (u:ℤ) =
      ((N/2:ℕ):ℤ) - (s:ℤ) - (u:ℤ) := by omega
  have hC : (((N-1:ℕ)/2:ℕ):ℤ) - (t:ℤ) - (u:ℤ) =
      (((N+1)/2:ℕ):ℤ) - (t:ℤ) - (u:ℤ) - 1 := by
    have hp : (N-1)/2 + 1 = (N+1)/2 := floor_half_pred_add_one hN
    omega
  rw [hA, hB, hC]

theorem cN_inner_pascal (Q : ℂ) (N s t u : ℕ) (hN : 2 ≤ N) (hs : 1 ≤ s)
    (hsum : s + t + u ≤ (N+1)/2) :
    cN Q (N-2) (s-1) t u + Q^s * cN Q (N-1) t s u =
      qGaussStar Q ((N:ℤ) - (s:ℤ) - (t:ℤ) - (u:ℤ)) u *
      qGaussStar Q (((N/2 : ℕ) : ℤ) - (s:ℤ) - (u:ℤ)) t *
      qGaussStar Q ((((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - (u:ℤ)) s := by
  rw [cN_pred_expand Q N s t u hN hs, cN_pred_expand' Q N s t u (by omega)]
  have hM : 0 ≤ ((((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - (u:ℤ) - 1) := by
    have : t + u ≤ (N-1)/2 := by omega
    omega
  have hp := qGaussStar_pascal Q hM s
  have hCeq : ((((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - (u:ℤ) - 1) + 1 =
      (((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - (u:ℤ) := by ring
  rw [hCeq] at hp
  rw [if_neg (by omega : s ≠ 0)] at hp
  rw [hp]
  ring

theorem cN_pred_u_expand (Q : ℂ) (N s t u : ℕ) (hN : 2 ≤ N) (hu : 1 ≤ u) :
    cN Q (N-2) s t (u-1) =
      qGaussStar Q ((N:ℤ) - (s:ℤ) - (t:ℤ) - (u:ℤ)) (u-1) *
      qGaussStar Q ((((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - (u:ℤ)) s *
      qGaussStar Q (((N/2 : ℕ) : ℤ) - (s:ℤ) - (u:ℤ)) t := by
  simp only [cN]
  have hA : ((N-2:ℕ):ℤ) + 1 - (s:ℤ) - (t:ℤ) - ((u-1:ℕ):ℤ) =
      (N:ℤ) - (s:ℤ) - (t:ℤ) - (u:ℤ) := by omega
  have hB : ((((N-2:ℕ)+1)/2:ℕ):ℤ) - (t:ℤ) - ((u-1:ℕ):ℤ) =
      (((N+1)/2:ℕ):ℤ) - (t:ℤ) - (u:ℤ) := by
    have hp : (N-1)/2 + 1 = (N+1)/2 := floor_half_pred_add_one (by omega)
    omega
  have hC : (((N-2:ℕ)/2:ℕ):ℤ) - (s:ℤ) - ((u-1:ℕ):ℤ) =
      ((N/2:ℕ):ℤ) - (s:ℤ) - (u:ℤ) := by
    have hsub : (N-2)/2 + 1 = N/2 := floor_half_subtwo_add_one hN
    omega
  rw [hA, hB, hC]

theorem cN_combined_pascal (Q : ℂ) (N s t u : ℕ) (hN : 2 ≤ N) (hs : 1 ≤ s) (hu : 1 ≤ u)
    (hsum : s + t + u ≤ (N+1)/2) :
    cN Q (N-2) s t (u-1) + Q^u * (cN Q (N-2) (s-1) t u + Q^s * cN Q (N-1) t s u) =
      cN Q N s t u := by
  rw [cN_pred_u_expand Q N s t u hN hu, cN_inner_pascal Q N s t u hN hs hsum]
  simp only [cN]
  have hM : 0 ≤ ((N:ℤ) - (s:ℤ) - (t:ℤ) - (u:ℤ)) := by
    have : s + t + u ≤ N := by omega
    omega
  have hp := qGaussStar_pascal Q hM u
  have hAeq : ((N:ℤ) - (s:ℤ) - (t:ℤ) - (u:ℤ)) + 1 =
      (N:ℤ) + 1 - (s:ℤ) - (t:ℤ) - (u:ℤ) := by ring
  rw [hAeq] at hp
  rw [if_neg (by omega : u ≠ 0)] at hp
  rw [hp]
  ring

theorem cN_eq_zero_of_not_support (Q : ℂ) (N s t u : ℕ) (h : (N+1)/2 < s+t+u) :
    cN Q N s t u = 0 := by
  by_contra hz
  exact (not_le.mpr h) (cN_support Q N s t u hz)

theorem qGaussStar_zero_of_neg_one_le (Q : ℂ) {M : ℤ} (h : -1 ≤ M) :
    qGaussStar Q M 0 = 1 := by
  by_cases hM : 0 ≤ M
  · simp only [qGaussStar, dif_pos hM]
    cases M.toNat with
    | zero => simp
    | succ k => simp
  · have hMneg : M < 0 := by omega
    have hM1 : M = -1 := by omega
    simp only [qGaussStar, dif_neg (not_le.mpr hMneg)]
    simp [hM1]

theorem cN_recurrence_coeff_su (Q : ℂ) (N s t u : ℕ) (hN : 2 ≤ N) (hs : 1 ≤ s) (hu : 1 ≤ u)
    (hsum : s + t + u ≤ (N+1)/2) :
    cN Q N s t u =
      (if s + t + u ≤ N/2 then Q^(s+u) * cN Q (N-1) t s u else 0) +
      Q^u * cN Q (N-2) (s-1) t u + cN Q (N-2) s t (u-1) := by
  by_cases hsum2 : s + t + u ≤ N/2
  · rw [if_pos hsum2]
    have h17 := cN_combined_pascal Q N s t u hN hs hu hsum
    rw [← h17]
    ring
  · rw [if_neg hsum2]
    have hzero : cN Q (N-1) t s u = 0 := by
      apply cN_eq_zero_of_not_support
      omega
    have h17 := cN_combined_pascal Q N s t u hN hs hu hsum
    rw [← h17, hzero]
    ring

theorem cN_recurrence_coeff_s_u0 (Q : ℂ) (N s t : ℕ) (hN : 2 ≤ N) (hs : 1 ≤ s)
    (hsum : s + t ≤ (N+1)/2) :
    cN Q N s t 0 =
      (if s + t ≤ N/2 then Q^s * cN Q (N-1) t s 0 else 0) +
      cN Q (N-2) (s-1) t 0 := by
  by_cases hsum2 : s + t ≤ N/2
  · rw [if_pos hsum2]
    rw [cN_pred_expand' Q N s t 0 (by omega), cN_pred_expand Q N s t 0 hN hs]
    simp only [cN]
    simp only [Nat.cast_zero, sub_zero]
    have h1 : -1 ≤ ((N:ℤ) + 1 - (s:ℤ) - (t:ℤ)) := by omega
    have h2 : -1 ≤ ((N:ℤ) - (s:ℤ) - (t:ℤ)) := by omega
    rw [qGaussStar_zero_of_neg_one_le Q h1, qGaussStar_zero_of_neg_one_le Q h2]
    have hM : 0 ≤ ((((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - 1) := by omega
    have hp := qGaussStar_pascal Q hM s
    have hAeq : ((((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - 1) + 1 = (((N+1)/2 : ℕ) : ℤ) - (t:ℤ) := by ring
    rw [hAeq] at hp
    rw [if_neg (by omega : s ≠ 0)] at hp
    rw [hp]
    ring
  · rw [if_neg hsum2]
    have hste : s + t = (N+1)/2 := by omega
    have hNodd : N % 2 = 1 := by omega
    have hleft : cN Q N s t 0 = qGaussStar Q ((t:ℤ) - 1) t := by
      simp only [cN]
      simp only [Nat.cast_zero, sub_zero]
      have hA : (N:ℤ) + 1 - (s:ℤ) - (t:ℤ) = (((N+1)/2 : ℕ) : ℤ) := by omega
      have hB : (((N+1)/2 : ℕ) : ℤ) - (t:ℤ) = (s:ℤ) := by omega
      have hC : (((N/2 : ℕ) : ℤ) - (s:ℤ)) = (t:ℤ) - 1 := by omega
      rw [hA, hB, hC]
      have h1 : -1 ≤ (((N+1)/2 : ℕ) : ℤ) := by omega
      rw [qGaussStar_zero_of_neg_one_le Q h1, qGaussStar_self Q s]
      simp
    have hright : cN Q (N-2) (s-1) t 0 = qGaussStar Q ((t:ℤ) - 1) t := by
      simp only [cN]
      simp only [Nat.cast_zero, sub_zero]
      have hA : ((N-2:ℕ):ℤ) + 1 - ((s-1:ℕ):ℤ) - (t:ℤ) = ((N/2 : ℕ) : ℤ) := by omega
      have hB : ((((N-2:ℕ)+1)/2 : ℕ) : ℤ) - (t:ℤ) = ((s-1:ℕ):ℤ) := by omega
      have hC : (((N-2:ℕ)/2 : ℕ) : ℤ) - ((s-1:ℕ):ℤ) = (t:ℤ) - 1 := by omega
      rw [hA, hB, hC]
      have h1 : -1 ≤ ((N/2 : ℕ) : ℤ) := by omega
      rw [qGaussStar_zero_of_neg_one_le Q h1, qGaussStar_self Q (s-1)]
      simp
    rw [hleft, hright]
    simp

theorem cN_recurrence_coeff_s0 (Q : ℂ) (N t u : ℕ) (hN : 2 ≤ N) (hu : 1 ≤ u)
    (hsum : t + u ≤ (N+1)/2) :
    cN Q N 0 t u =
      (if t + u ≤ N/2 then Q^u * cN Q (N-1) t 0 u else 0) +
      cN Q (N-2) 0 t (u-1) := by
  by_cases hsum2 : t + u ≤ N/2
  · rw [if_pos hsum2]
    rw [cN_pred_expand' Q N 0 t u (by omega), cN_pred_u_expand Q N 0 t u hN hu]
    simp only [cN]
    simp only [Nat.cast_zero, sub_zero]
    have h2 : -1 ≤ (((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - (u:ℤ) := by omega
    have h3 : -1 ≤ (((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - (u:ℤ) - 1 := by omega
    rw [qGaussStar_zero_of_neg_one_le Q h2, qGaussStar_zero_of_neg_one_le Q h3]
    have hM : 0 ≤ ((N:ℤ) - (t:ℤ) - (u:ℤ)) := by omega
    have hp := qGaussStar_pascal Q hM u
    have hAeq : ((N:ℤ) - (t:ℤ) - (u:ℤ)) + 1 = (N:ℤ) + 1 - (t:ℤ) - (u:ℤ) := by ring
    rw [hAeq] at hp
    rw [if_neg (by omega : u ≠ 0)] at hp
    rw [hp]
    ring
  · rw [if_neg hsum2]
    have hste : t + u = (N+1)/2 := by omega
    have hNodd : N % 2 = 1 := by omega
    by_cases ht : t = 0
    · subst ht
      have hu_eq : u = (N+1)/2 := by omega
      have hL : cN Q N 0 0 u = 1 := by
        simp only [cN]
        simp only [Nat.cast_zero, sub_zero]
        rw [hu_eq]
        have hA : (N:ℤ) + 1 - (((N+1)/2 : ℕ) : ℤ) = (((N+1)/2 : ℕ) : ℤ) := by omega
        have hB : (((N+1)/2 : ℕ) : ℤ) - (((N+1)/2 : ℕ) : ℤ) = 0 := by ring
        have hC : (((N/2 : ℕ) : ℤ) - (((N+1)/2 : ℕ) : ℤ)) = -1 := by omega
        rw [hA, hB, hC]
        rw [qGaussStar_self, qGaussStar_zero_zero, qGaussStar_neg_one_zero]
        simp
      have hR : cN Q (N-2) 0 0 (u-1) = 1 := by
        simp only [cN]
        simp only [Nat.cast_zero, sub_zero]
        rw [hu_eq]
        have hcast : ((((N+1)/2 - 1 : ℕ)) : ℤ) = (((N+1)/2 : ℕ) : ℤ) - 1 := by omega
        rw [hcast]
        have hA2 : ((N-2:ℕ):ℤ) + 1 - ((((N+1)/2 : ℕ) : ℤ) - 1) = ((N/2 : ℕ) : ℤ) := by omega
        have hB2 : ((((N-2:ℕ)+1)/2 : ℕ) : ℤ) - ((((N+1)/2 : ℕ) : ℤ) - 1) = 0 := by omega
        have hC2 : (((N-2:ℕ)/2 : ℕ) : ℤ) - ((((N+1)/2 : ℕ) : ℤ) - 1) = -1 := by omega
        rw [hA2, hB2, hC2]
        have hN2 : (N+1)/2 - 1 = N/2 := by omega
        rw [hN2]
        rw [qGaussStar_self, qGaussStar_zero_zero, qGaussStar_neg_one_zero]
        simp
      rw [hL, hR]
      simp
    · have ht1 : 1 ≤ t := by omega
      have hz : qGaussStar Q ((t:ℤ) - 1) t = 0 := by
        have hz' : qGaussStar Q ((t-1:ℕ):ℤ) t = 0 := qGaussStar_eq_zero_of_nat_lt Q (by omega)
        rwa [Nat.cast_sub ht1] at hz'
      have hleft : cN Q N 0 t u = 0 := by
        simp only [cN]
        simp only [Nat.cast_zero, sub_zero]
        have hA : (N:ℤ) + 1 - (t:ℤ) - (u:ℤ) = (((N+1)/2 : ℕ) : ℤ) := by omega
        have hB : (((N+1)/2 : ℕ) : ℤ) - (t:ℤ) - (u:ℤ) = 0 := by omega
        have hC : (((N/2 : ℕ) : ℤ) - (u:ℤ)) = (t:ℤ) - 1 := by omega
        rw [hA, hB, hC]
        rw [qGaussStar_zero_zero, hz]
        simp
      have hright : cN Q (N-2) 0 t (u-1) = 0 := by
        simp only [cN]
        simp only [Nat.cast_zero, sub_zero]
        have hA : ((N-2:ℕ):ℤ) + 1 - (t:ℤ) - ((u-1:ℕ):ℤ) = ((N/2 : ℕ) : ℤ) := by omega
        have hB : ((((N-2:ℕ)+1)/2 : ℕ) : ℤ) - (t:ℤ) - ((u-1:ℕ):ℤ) = 0 := by omega
        have hC : (((N-2:ℕ)/2 : ℕ) : ℤ) - ((u-1:ℕ):ℤ) = (t:ℤ) - 1 := by omega
        rw [hA, hB, hC]
        rw [qGaussStar_zero_zero, hz]
        simp
      rw [hleft, hright]
      simp

theorem cN_recurrence_coeff_s0_u0 (Q : ℂ) (N t : ℕ) (hN : 2 ≤ N) :
    cN Q N 0 t 0 = (if t ≤ N/2 then cN Q (N-1) t 0 0 else 0) := by
  by_cases ht : t ≤ N/2
  · rw [if_pos ht]
    simp only [cN]
    simp only [Nat.cast_zero, sub_zero]
    have hN1 : N - 1 + 1 = N := by omega
    rw [hN1]
    have hNsub : ((N-1:ℕ):ℤ) = (N:ℤ) - 1 := by omega
    rw [hNsub]
    have hNsub2 : (N:ℤ) - 1 + 1 = (N:ℤ) := by ring
    rw [hNsub2]
    have h1 : -1 ≤ ((N:ℤ) + 1 - (t:ℤ)) := by omega
    have h2 : -1 ≤ (((N+1)/2 : ℕ) : ℤ) - (t:ℤ) := by omega
    have h3 : -1 ≤ (((N-1:ℕ)/2 : ℕ) : ℤ) - (t:ℤ) := by omega
    have h4 : -1 ≤ (N:ℤ) - (t:ℤ) := by omega
    rw [qGaussStar_zero_of_neg_one_le Q h1, qGaussStar_zero_of_neg_one_le Q h2,
        qGaussStar_zero_of_neg_one_le Q h3, qGaussStar_zero_of_neg_one_le Q h4]
    ring
  · rw [if_neg ht]
    have hz : cN Q N 0 t 0 = 0 := by
      simp only [cN]
      simp only [Nat.cast_zero, sub_zero]
      have hlt : N/2 < t := by omega
      have hz' : qGaussStar Q ((N/2 : ℕ) : ℤ) t = 0 := qGaussStar_eq_zero_of_nat_lt Q hlt
      rw [hz']
      simp
    rw [hz]

theorem Pfin_zero (Q a b lam : ℂ) : Pfin Q a b lam 0 = 1 := by
  simp [Pfin, cN, E, Delta]

theorem Pfin_one (Q a b lam : ℂ) : Pfin Q a b lam 1 = 1 + a*Q + lam*Q := by
  simp only [Pfin]
  norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp [cN, E, Delta]
  ring

theorem box_extend (f : ℕ → ℕ → ℕ → ℂ) {K K' : ℕ} (hKK' : K ≤ K')
    (hz : ∀ s t u, K < s + t + u → f s t u = 0) :
    (∑ s ∈ Finset.range (K+1), ∑ t ∈ Finset.range (K+1), ∑ u ∈ Finset.range (K+1), f s t u)
    = ∑ s ∈ Finset.range (K'+1), ∑ t ∈ Finset.range (K'+1), ∑ u ∈ Finset.range (K'+1), f s t u := by
  have hsub : Finset.range (K+1) ⊆ Finset.range (K'+1) :=
    Finset.range_subset_range.mpr (by omega)
  have hU : ∀ s t, (∑ u ∈ Finset.range (K+1), f s t u)
      = ∑ u ∈ Finset.range (K'+1), f s t u := by
    intro s t
    apply Finset.sum_subset hsub
    intro u _ hu
    simp only [Finset.mem_range, not_lt] at hu
    exact hz s t u (by omega)
  have hT : ∀ s, (∑ t ∈ Finset.range (K+1), ∑ u ∈ Finset.range (K'+1), f s t u)
      = ∑ t ∈ Finset.range (K'+1), ∑ u ∈ Finset.range (K'+1), f s t u := by
    intro s
    apply Finset.sum_subset hsub
    intro t _ ht
    simp only [Finset.mem_range, not_lt] at ht
    exact Finset.sum_eq_zero fun u _ => hz s t u (by omega)
  simp only [hU, hT]
  apply Finset.sum_subset hsub
  intro s _ hs
  simp only [Finset.mem_range, not_lt] at hs
  exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun u _ => hz s t u (by omega)

theorem Pfin_recurrence_R1 (Q a b lam : ℂ) (N : ℕ) (hN : 2 ≤ N) :
    Pfin Q b (a*Q) (lam*Q) (N-1) =
      ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), R1 Q a b lam N s t u := by
  have hstep1 : Pfin Q b (a*Q) (lam*Q) (N-1) = ∑ s ∈ Finset.range (N/2 + 1), ∑ t ∈ Finset.range (N/2 + 1), ∑ u ∈ Finset.range (N/2 + 1), (if s+t+u ≤ N/2 then b^s * (a*Q)^t * (lam*Q)^u * Q^(E s t u) * cN Q (N-1) s t u else 0) := by
    have hN1 : ((N-1)+1)/2 = N/2 := by omega
    simp [Pfin, hN1]
  have hstep2 : (∑ s ∈ Finset.range (N/2 + 1), ∑ t ∈ Finset.range (N/2 + 1), ∑ u ∈ Finset.range (N/2 + 1), (if s+t+u ≤ N/2 then b^s * (a*Q)^t * (lam*Q)^u * Q^(E s t u) * cN Q (N-1) s t u else 0))
    = ∑ s ∈ Finset.range (N/2 + 1), ∑ t ∈ Finset.range (N/2 + 1), ∑ u ∈ Finset.range (N/2 + 1), R1 Q a b lam N s t u := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro u hu
    simp only [R1]
    rw [E_swap s t u]
    split_ifs <;> first | (exfalso; omega) | ring
  have hstep3 : (∑ s ∈ Finset.range (N/2 + 1), ∑ t ∈ Finset.range (N/2 + 1), ∑ u ∈ Finset.range (N/2 + 1), R1 Q a b lam N s t u)
    = ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), R1 Q a b lam N s t u := by
    apply box_extend (f := R1 Q a b lam N) (K := N/2) (K' := (N+1)/2) (by omega)
    intro s t u h
    simp only [R1]
    rw [if_neg (by omega)]
  rw [hstep1, hstep2, hstep3]

theorem Pfin_recurrence_R2 (Q a b lam : ℂ) (N : ℕ) (hN : 2 ≤ N) :
    (a*Q + lam*Q) * Pfin Q (a*Q) (b*Q) (lam*Q^2) (N-2) =
      ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), R2 Q a b lam N s t u := by
  have hstep1 : (a*Q + lam*Q) * Pfin Q (a*Q) (b*Q) (lam*Q^2) (N-2)
      = (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), (a*Q) * (if s+t+u ≤ (N-1)/2 then (a*Q)^s * (b*Q)^t * (lam*Q^2)^u * Q^(E s t u) * cN Q (N-2) s t u else 0))
      + (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), (lam*Q) * (if s+t+u ≤ (N-1)/2 then (a*Q)^s * (b*Q)^t * (lam*Q^2)^u * Q^(E s t u) * cN Q (N-2) s t u else 0)) := by
    have hN2 : (N - 2 + 1) / 2 = (N - 1) / 2 := by omega
    rw [Pfin, hN2, add_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;>
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
  have hstep2 : (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), (a*Q) * (if s+t+u ≤ (N-1)/2 then (a*Q)^s * (b*Q)^t * (lam*Q^2)^u * Q^(E s t u) * cN Q (N-2) s t u else 0))
      = ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), (if 1 ≤ s ∧ s+t+u ≤ (N+1)/2 then a^s * b^t * lam^u * Q^(E s t u + u) * cN Q (N-2) (s-1) t u else 0) := by
    let h : ℕ → ℕ → ℕ → ℂ := fun s t u => if 1 ≤ s ∧ s+t+u ≤ (N+1)/2 then a^s * b^t * lam^u * Q^(E s t u + u) * cN Q (N-2) (s-1) t u else 0
    let g : ℕ → ℕ → ℕ → ℂ := fun s t u => (a*Q) * (if s+t+u ≤ (N-1)/2 then (a*Q)^s * (b*Q)^t * (lam*Q^2)^u * Q^(E s t u) * cN Q (N-2) s t u else 0)
    have hRHS1 : (∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), h s t u)
      = ∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), h (s+1) t u := by
      have hN2 : (N+1)/2 = (N-1)/2 + 1 := by omega
      rw [hN2, Finset.sum_range_succ']
      simp [h]
    have hRHS2 : (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), h (s+1) t u)
      = ∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h (s+1) t u := by
      have hsub : Finset.range ((N-1)/2 + 1) ⊆ Finset.range ((N+1)/2 + 1) :=
        Finset.range_subset_range.mpr (by omega)
      have hU : ∀ s t, (∑ u ∈ Finset.range ((N-1)/2 + 1), h (s+1) t u)
          = ∑ u ∈ Finset.range ((N+1)/2 + 1), h (s+1) t u := by
        intro s t
        apply Finset.sum_subset hsub
        intro u _ hu
        simp only [Finset.mem_range, not_lt] at hu
        simp only [h]
        rw [if_neg]
        intro hguard
        omega
      have hT : ∀ s, (∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), h (s+1) t u)
          = ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), h (s+1) t u := by
        intro s
        apply Finset.sum_subset hsub
        intro t _ ht
        simp only [Finset.mem_range, not_lt] at ht
        apply Finset.sum_eq_zero
        intro u _
        simp only [h]
        rw [if_neg]
        intro hguard
        omega
      simp only [hU, hT]
    have hRHS3 : (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h (s+1) t u)
      = ∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), g s t u := by
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro u hu
      simp only [h, g]
      have hN2 : (N+1)/2 = (N-1)/2 + 1 := by omega
      have hguard : (1 ≤ s+1 ∧ s+1+t+u ≤ (N+1)/2) ↔ (s+t+u ≤ (N-1)/2) := by
        rw [hN2]
        constructor <;> intro hh <;> omega
      rw [if_congr hguard rfl rfl]
      by_cases hsum : s+t+u ≤ (N-1)/2
      · rw [if_pos hsum, if_pos hsum]
        have hE : E (s+1) t u + u = E s t u + (s+1) + t + 2*u := by
          have hh := E_shift_s (s := s+1) (t := t) (u := u) (by omega)
          simp only [Nat.add_sub_cancel] at hh
          omega
        have hs1 : s + 1 - 1 = s := by omega
        rw [hE, hs1]
        ring
      · rw [if_neg hsum, if_neg hsum, mul_zero]
    exact (hRHS1.trans (hRHS2.trans hRHS3)).symm
  have hstep3 : (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), (lam*Q) * (if s+t+u ≤ (N-1)/2 then (a*Q)^s * (b*Q)^t * (lam*Q^2)^u * Q^(E s t u) * cN Q (N-2) s t u else 0))
      = ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), (if 1 ≤ u ∧ s+t+u ≤ (N+1)/2 then a^s * b^t * lam^u * Q^(E s t u) * cN Q (N-2) s t (u-1) else 0) := by
    let h : ℕ → ℕ → ℕ → ℂ := fun s t u => if 1 ≤ u ∧ s+t+u ≤ (N+1)/2 then a^s * b^t * lam^u * Q^(E s t u) * cN Q (N-2) s t (u-1) else 0
    let g : ℕ → ℕ → ℕ → ℂ := fun s t u => (lam*Q) * (if s+t+u ≤ (N-1)/2 then (a*Q)^s * (b*Q)^t * (lam*Q^2)^u * Q^(E s t u) * cN Q (N-2) s t u else 0)
    have hRHS1 : (∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), h s t u)
      = ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1) := by
      have hN2 : (N+1)/2 = (N-1)/2 + 1 := by omega
      rw [hN2]
      simp only [Finset.sum_range_succ']
      simp [h]
    have hRHS2 : (∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1))
      = ∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1) := by
      have hsub : Finset.range ((N-1)/2 + 1) ⊆ Finset.range ((N+1)/2 + 1) :=
        Finset.range_subset_range.mpr (by omega)
      have hT : ∀ s, (∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1))
          = ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1) := by
        intro s
        apply Finset.sum_subset hsub
        intro t _ ht
        simp only [Finset.mem_range, not_lt] at ht
        apply Finset.sum_eq_zero
        intro u _
        simp only [h]
        rw [if_neg]
        intro hguard
        omega
      have hS : (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1))
          = ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1) := by
        apply Finset.sum_subset hsub
        intro s _ hs
        simp only [Finset.mem_range, not_lt] at hs
        apply Finset.sum_eq_zero
        intro t _
        apply Finset.sum_eq_zero
        intro u _
        simp only [h]
        rw [if_neg]
        intro hguard
        omega
      simp only [hT, hS]
    have hRHS3 : (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1))
      = ∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), g s t u := by
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro u hu
      simp only [h, g]
      have hN2 : (N+1)/2 = (N-1)/2 + 1 := by omega
      have hguard : (1 ≤ u+1 ∧ s+t+(u+1) ≤ (N+1)/2) ↔ (s+t+u ≤ (N-1)/2) := by
        rw [hN2]
        constructor <;> intro hh <;> omega
      rw [if_congr hguard rfl rfl]
      by_cases hsum : s+t+u ≤ (N-1)/2
      · rw [if_pos hsum, if_pos hsum]
        have hE : E s t (u+1) = E s t u + s + t + 2*u + 1 := by
          have hh := E_shift_u (s := s) (t := t) (u := u+1) (by omega)
          simp only [Nat.add_sub_cancel] at hh
          omega
        have hu1 : u + 1 - 1 = u := by omega
        rw [hE, hu1]
        ring
      · rw [if_neg hsum, if_neg hsum, mul_zero]
    exact (hRHS1.trans (hRHS2.trans hRHS3)).symm
  rw [hstep1, hstep2, hstep3]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.sum_add_distrib]
  rfl

theorem Pfin_recurrence (Q a b lam : ℂ) (N : ℕ) (hN : 2 ≤ N) :
    Pfin Q a b lam N =
      Pfin Q b (a*Q) (lam*Q) (N-1) +
      (a*Q + lam*Q) * Pfin Q (a*Q) (b*Q) (lam*Q^2) (N-2) := by
  let L : ℕ → ℕ → ℕ → ℂ := fun s t u =>
    if s + t + u ≤ (N+1)/2 then a^s * b^t * lam^u * Q^(E s t u) * cN Q N s t u else 0
  let R1 : ℕ → ℕ → ℕ → ℂ := fun s t u =>
    if s + t + u ≤ N/2 then a^s * b^t * lam^u * Q^(s+u+E s t u) * cN Q (N-1) t s u else 0
  let R2 : ℕ → ℕ → ℕ → ℂ := fun s t u =>
    (if 1 ≤ s ∧ s + t + u ≤ (N+1)/2 then a^s * b^t * lam^u * Q^(E s t u + u) * cN Q (N-2) (s-1) t u else 0)
    + (if 1 ≤ u ∧ s + t + u ≤ (N+1)/2 then a^s * b^t * lam^u * Q^(E s t u) * cN Q (N-2) s t (u-1) else 0)
  have hL : Pfin Q a b lam N = ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), L s t u := by
    simp [Pfin, L]
  have hR1 : Pfin Q b (a*Q) (lam*Q) (N-1) = ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), R1 s t u := by
    have hstep1 : Pfin Q b (a*Q) (lam*Q) (N-1) = ∑ s ∈ Finset.range (N/2 + 1), ∑ t ∈ Finset.range (N/2 + 1), ∑ u ∈ Finset.range (N/2 + 1), (if s+t+u ≤ N/2 then b^s * (a*Q)^t * (lam*Q)^u * Q^(E s t u) * cN Q (N-1) s t u else 0) := by
      have hN1 : ((N-1)+1)/2 = N/2 := by omega
      simp [Pfin, hN1]
    have hstep2 : (∑ s ∈ Finset.range (N/2 + 1), ∑ t ∈ Finset.range (N/2 + 1), ∑ u ∈ Finset.range (N/2 + 1), (if s+t+u ≤ N/2 then b^s * (a*Q)^t * (lam*Q)^u * Q^(E s t u) * cN Q (N-1) s t u else 0))
      = ∑ s ∈ Finset.range (N/2 + 1), ∑ t ∈ Finset.range (N/2 + 1), ∑ u ∈ Finset.range (N/2 + 1), R1 s t u := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro u hu
      simp only [R1]
      rw [E_swap s t u]
      split_ifs <;> first | (exfalso; omega) | ring
    have hstep3 : (∑ s ∈ Finset.range (N/2 + 1), ∑ t ∈ Finset.range (N/2 + 1), ∑ u ∈ Finset.range (N/2 + 1), R1 s t u)
      = ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), R1 s t u := by
      apply box_extend (f := R1) (K := N/2) (K' := (N+1)/2) (by omega)
      intro s t u h
      simp only [R1]
      rw [if_neg (by omega)]
    rw [hstep1, hstep2, hstep3]
  have hR2 : (a*Q + lam*Q) * Pfin Q (a*Q) (b*Q) (lam*Q^2) (N-2) = ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), R2 s t u := by
    have hstep1 : (a*Q + lam*Q) * Pfin Q (a*Q) (b*Q) (lam*Q^2) (N-2)
      = (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), (a*Q) * (if s+t+u ≤ (N-1)/2 then (a*Q)^s * (b*Q)^t * (lam*Q^2)^u * Q^(E s t u) * cN Q (N-2) s t u else 0))
      + (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), (lam*Q) * (if s+t+u ≤ (N-1)/2 then (a*Q)^s * (b*Q)^t * (lam*Q^2)^u * Q^(E s t u) * cN Q (N-2) s t u else 0)) := by
      have hN2 : (N - 2 + 1) / 2 = (N - 1) / 2 := by omega
      rw [Pfin, hN2, add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;>
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
    have hstep2 : (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), (a*Q) * (if s+t+u ≤ (N-1)/2 then (a*Q)^s * (b*Q)^t * (lam*Q^2)^u * Q^(E s t u) * cN Q (N-2) s t u else 0))
      = ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), (if 1 ≤ s ∧ s+t+u ≤ (N+1)/2 then a^s * b^t * lam^u * Q^(E s t u + u) * cN Q (N-2) (s-1) t u else 0) := by
      let h : ℕ → ℕ → ℕ → ℂ := fun s t u => if 1 ≤ s ∧ s+t+u ≤ (N+1)/2 then a^s * b^t * lam^u * Q^(E s t u + u) * cN Q (N-2) (s-1) t u else 0
      let g : ℕ → ℕ → ℕ → ℂ := fun s t u => (a*Q) * (if s+t+u ≤ (N-1)/2 then (a*Q)^s * (b*Q)^t * (lam*Q^2)^u * Q^(E s t u) * cN Q (N-2) s t u else 0)
      have hRHS1 : (∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), h s t u)
        = ∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), h (s+1) t u := by
        have hN2 : (N+1)/2 = (N-1)/2 + 1 := by omega
        rw [hN2, Finset.sum_range_succ']
        simp [h]
      have hRHS2 : (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), h (s+1) t u)
        = ∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h (s+1) t u := by
        have hsub : Finset.range ((N-1)/2 + 1) ⊆ Finset.range ((N+1)/2 + 1) :=
          Finset.range_subset_range.mpr (by omega)
        have hU : ∀ s t, (∑ u ∈ Finset.range ((N-1)/2 + 1), h (s+1) t u)
            = ∑ u ∈ Finset.range ((N+1)/2 + 1), h (s+1) t u := by
          intro s t
          apply Finset.sum_subset hsub
          intro u _ hu
          simp only [Finset.mem_range, not_lt] at hu
          simp only [h]
          rw [if_neg]
          intro hguard
          omega
        have hT : ∀ s, (∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), h (s+1) t u)
            = ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), h (s+1) t u := by
          intro s
          apply Finset.sum_subset hsub
          intro t _ ht
          simp only [Finset.mem_range, not_lt] at ht
          apply Finset.sum_eq_zero
          intro u _
          simp only [h]
          rw [if_neg]
          intro hguard
          omega
        simp only [hU, hT]
      have hRHS3 : (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h (s+1) t u)
        = ∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), g s t u := by
        apply Finset.sum_congr rfl
        intro s hs
        apply Finset.sum_congr rfl
        intro t ht
        apply Finset.sum_congr rfl
        intro u hu
        simp only [h, g]
        have hN2 : (N+1)/2 = (N-1)/2 + 1 := by omega
        have hguard : (1 ≤ s+1 ∧ s+1+t+u ≤ (N+1)/2) ↔ (s+t+u ≤ (N-1)/2) := by
          rw [hN2]
          constructor <;> intro hh <;> omega
        rw [if_congr hguard rfl rfl]
        by_cases hsum : s+t+u ≤ (N-1)/2
        · rw [if_pos hsum, if_pos hsum]
          have hE : E (s+1) t u + u = E s t u + (s+1) + t + 2*u := by
            have hh := E_shift_s (s := s+1) (t := t) (u := u) (by omega)
            simp only [Nat.add_sub_cancel] at hh
            omega
          have hs1 : s + 1 - 1 = s := by omega
          rw [hE, hs1]
          ring
        · rw [if_neg hsum, if_neg hsum, mul_zero]
      exact (hRHS1.trans (hRHS2.trans hRHS3)).symm
    have hstep3 : (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), (lam*Q) * (if s+t+u ≤ (N-1)/2 then (a*Q)^s * (b*Q)^t * (lam*Q^2)^u * Q^(E s t u) * cN Q (N-2) s t u else 0))
      = ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), (if 1 ≤ u ∧ s+t+u ≤ (N+1)/2 then a^s * b^t * lam^u * Q^(E s t u) * cN Q (N-2) s t (u-1) else 0) := by
      let h : ℕ → ℕ → ℕ → ℂ := fun s t u => if 1 ≤ u ∧ s+t+u ≤ (N+1)/2 then a^s * b^t * lam^u * Q^(E s t u) * cN Q (N-2) s t (u-1) else 0
      let g : ℕ → ℕ → ℕ → ℂ := fun s t u => (lam*Q) * (if s+t+u ≤ (N-1)/2 then (a*Q)^s * (b*Q)^t * (lam*Q^2)^u * Q^(E s t u) * cN Q (N-2) s t u else 0)
      have hRHS1 : (∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N+1)/2 + 1), h s t u)
        = ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1) := by
        have hN2 : (N+1)/2 = (N-1)/2 + 1 := by omega
        rw [hN2]
        simp only [Finset.sum_range_succ']
        simp [h]
      have hRHS2 : (∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1))
        = ∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1) := by
        have hsub : Finset.range ((N-1)/2 + 1) ⊆ Finset.range ((N+1)/2 + 1) :=
          Finset.range_subset_range.mpr (by omega)
        have hT : ∀ s, (∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1))
            = ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1) := by
          intro s
          apply Finset.sum_subset hsub
          intro t _ ht
          simp only [Finset.mem_range, not_lt] at ht
          apply Finset.sum_eq_zero
          intro u _
          simp only [h]
          rw [if_neg]
          intro hguard
          omega
        have hS : (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1))
            = ∑ s ∈ Finset.range ((N+1)/2 + 1), ∑ t ∈ Finset.range ((N+1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1) := by
          apply Finset.sum_subset hsub
          intro s _ hs
          simp only [Finset.mem_range, not_lt] at hs
          apply Finset.sum_eq_zero
          intro t _
          apply Finset.sum_eq_zero
          intro u _
          simp only [h]
          rw [if_neg]
          intro hguard
          omega
        simp only [hT, hS]
      have hRHS3 : (∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), h s t (u+1))
        = ∑ s ∈ Finset.range ((N-1)/2 + 1), ∑ t ∈ Finset.range ((N-1)/2 + 1), ∑ u ∈ Finset.range ((N-1)/2 + 1), g s t u := by
        apply Finset.sum_congr rfl
        intro s hs
        apply Finset.sum_congr rfl
        intro t ht
        apply Finset.sum_congr rfl
        intro u hu
        simp only [h, g]
        have hN2 : (N+1)/2 = (N-1)/2 + 1 := by omega
        have hguard : (1 ≤ u+1 ∧ s+t+(u+1) ≤ (N+1)/2) ↔ (s+t+u ≤ (N-1)/2) := by
          rw [hN2]
          constructor <;> intro hh <;> omega
        rw [if_congr hguard rfl rfl]
        by_cases hsum : s+t+u ≤ (N-1)/2
        · rw [if_pos hsum, if_pos hsum]
          have hE : E s t (u+1) = E s t u + s + t + 2*u + 1 := by
            have hh := E_shift_u (s := s) (t := t) (u := u+1) (by omega)
            simp only [Nat.add_sub_cancel] at hh
            omega
          have hu1 : u + 1 - 1 = u := by omega
          rw [hE, hu1]
          ring
        · rw [if_neg hsum, if_neg hsum, mul_zero]
      exact (hRHS1.trans (hRHS2.trans hRHS3)).symm
    rw [hstep1, hstep2, hstep3]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← Finset.sum_add_distrib]
  have hcoeff : ∀ s t u, L s t u = R1 s t u + R2 s t u := by
    intro s t u
    simp only [L, R1, R2]
    by_cases hsum : s + t + u ≤ (N+1)/2
    · rcases Nat.eq_zero_or_pos s with hs | hs <;>
        rcases Nat.eq_zero_or_pos u with hu | hu
      · subst hs; subst hu
        rw [cN_recurrence_coeff_s0_u0 Q N t hN]
        split_ifs <;> first | (exfalso; omega) | ring
      · subst hs
        rw [cN_recurrence_coeff_s0 Q N t u hN (by omega) (by omega)]
        split_ifs <;> first | (exfalso; omega) | ring
      · subst hu
        rw [cN_recurrence_coeff_s_u0 Q N s t hN (by omega) (by omega)]
        split_ifs <;> first | (exfalso; omega) | ring
      · rw [cN_recurrence_coeff_su Q N s t u hN (by omega) (by omega) hsum]
        split_ifs <;> first | (exfalso; omega) | ring
    · split_ifs <;> first | (exfalso; omega) | ring
  rw [hL, hR1, hR2]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  exact hcoeff s t u


end
end RamanujanLostNotebook.PartI


