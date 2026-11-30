-- Prove2me | solution 1 for OpenProblems.QEDE003.trinomial_parameter_exists
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T09:43:37.134132+00:00
-- url     : https://prove2.me/submissions/4f67a717-9b72-4f98-b368-d396cec0f33b

import Mathlib
import Definitions.hex_12.hex_61.Def_QED_E003
import Definitions.hex_7c.hex_db.Def_QED_E003_TrinomialModel
import Definitions.hex_08.hex_96.Def_QED_E003_KellerLift

open Polynomial

namespace OpenProblems.QEDE003


private theorem parameter_root_exists (n : ℕ) (hn : 3 ≤ n) :
    ∃ z : ℂ, (1+z)^n - z^n - (n:ℂ)*z^(n-1) = 0 := by
  let F : Polynomial ℂ := (1 + X)^n - X^n - C (n : ℂ) * X^(n-1)
  have hp : n + 2 < 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have hn0 : n ≠ 0 := by omega
  have hn1 : n-1 ≠ 0 := by omega
  have hd : F.degree ≠ 0 := by
    intro h
    have hc := Polynomial.eq_C_of_degree_eq_zero h
    have he : F.eval 1 = F.eval 0 := by rw [hc]; simp
    simp [F, hn0, hn1] at he
    norm_num at he
    have hpC : (2 : ℂ)^n ≠ (n : ℂ) + 2 := by exact_mod_cast (Nat.ne_of_gt hp)
    apply hpC
    linear_combination he
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root F hd
  exact ⟨z, by simpa [F, Polynomial.IsRoot] using hz⟩

private theorem parameter_not_pos (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hr : 0 < r) :
    (1+(r:ℂ))^n - (r:ℂ)^n - (n:ℂ)*(r:ℂ)^(n-1) ≠ 0 := by
  have gap (k : ℕ) :
      r^(k+2) + ((k:ℝ)+2)*r^(k+1) < (1+r)^(k+2) := by
    induction k with
    | zero => norm_num; nlinarith
    | succ k ih =>
      have hm := mul_lt_mul_of_pos_right ih (by linarith : 0 < 1+r)
      have hnneg : 0 ≤ ((k:ℝ)+2)*r^(k+1) := by positivity
      push_cast
      simp only [Nat.succ_add, pow_succ] at hm hnneg ⊢
      nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  intro he
  have heR : (1+r)^(k+2) - r^(k+2) - ((k+2:ℕ):ℝ)*r^(k+1) = 0 := by
    exact_mod_cast he
  push_cast at heR
  linarith [gap k]

private theorem all_parameter_roots_good (n : ℕ) (hn : 3 ≤ n) (z : ℂ)
    (hroot : (1 + z)^n - z^n - (n : ℂ) * z^(n-1) = 0) :
    GoodLambda n z := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  let N : ℂ := (k : ℂ) + 2
  let U := (1 + z)^k
  let V := z^(k+1)
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast (by omega : k+2 ≠ 0)
  have hNm : N - 1 ≠ 0 := by
    have : (k : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by omega : k+1 ≠ 0)
    convert this using 1
    dsimp [N]
    ring
  have hz : z ≠ 0 := by
    intro h
    subst z
    simp at hroot
  have hV : V ≠ 0 := pow_ne_zero _ hz
  have hF : U*(1+z)^2 - V*z - N*V = 0 := by
    simpa [U, V, N, pow_succ, mul_assoc] using hroot
  -- Multiplying the difference of the two powers by 1 + z clears the denominator of c.
  have hlink : (U*(1+z)-V)*(1+z) = (N-1)*V := by
    linear_combination hF
  have hcForm : liftC (k+2) z = -N * (U*(1+z)-V) := by
    simp [liftC, liftP, N, U, V, pow_succ]
    ring
  have hdForm : (liftP (k+2) z).derivative.eval 1 = N*(N-1)*U := by
    simp [liftP, Polynomial.derivative_pow, N, U]
    ring
  have hc : liftC (k+2) z ≠ 0 := by
    rw [hcForm]
    intro h
    have hd := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hN)
    rw [hd, zero_mul] at hlink
    exact (mul_ne_zero hNm hV) hlink.symm
  refine ⟨hroot, hc, ?_⟩
  intro hkappa
  have hbad := (div_eq_iff hc).mp (show (liftP (k+2) z).derivative.eval 1 /
        liftC (k+2) z = -2 from hkappa)
  rw [hcForm, hdForm] at hbad
  have hbad' : (N-1)*U = 2*(U*(1+z)-V) := by
    apply mul_left_cancel₀ hN
    linear_combination hbad
  -- Eliminate U from the root equation and the derivative equation.
  have hprod : ((N-1)*V)*(z-(N-2)) = 0 := by
    linear_combination (N-1)*hF - (1+z)^2*hbad' - (2*(1+z))*hlink
  have heq := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hNm hV)
  have hzk : z = (k : ℂ) := by
    dsimp [N] at heq
    linear_combination heq
  have hkr : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  apply parameter_not_pos (k+2) hn (k : ℝ) hkr
  simpa [hzk] using hroot

end OpenProblems.QEDE003

open OpenProblems.QEDE003 in
theorem solution (n : ℕ) (hn : 3 ≤ n) :
    ∃ lam : ℂ, GoodLambda n lam := by
  obtain ⟨z, hz⟩ := parameter_root_exists n hn
  exact ⟨z, all_parameter_roots_good n hn z hz⟩
