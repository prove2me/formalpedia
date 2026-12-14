-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_8_4_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T05:46:14.522641+00:00
-- url     : https://prove2.me/submissions/f0bab531-ce6c-4710-8dba-8d1edf685342

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_c1.hex_88.Def_RNotes_P2M_PartI_entry_1_9_1_core_aux

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_8_4_p01`

Title: Fourth-power argument from k.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.8.4, p. 37, unnumbered.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
open scoped BigOperators Topology

noncomputable section

private lemma exp_log_nat (q : ℝ) (hq : 0 < q) (n : ℕ) :
    Complex.exp ((n:ℂ)*(Real.log q:ℂ)) = (q:ℂ)^n := by
  rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hq]

private lemma R_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch1R (Real.log q:ℂ) = (R q:ℂ) := by
  have hroot : Complex.exp ((Real.log q:ℂ)/5) =
      ((q^((1:ℝ)/5):ℝ):ℂ) := by
    rw [Real.rpow_def_of_pos h0, Complex.ofReal_exp]
    push_cast
    congr 1 <;> ring
  have hbase : Complex.exp (Real.log q:ℂ) = (q:ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log h0]
  have h5 : |q^5| < 1 := abs_pow_lt q h0 h1 5 (by decide)
  have he5 : Complex.exp (5*(Real.log q:ℂ)) = (q:ℂ)^5 := by
    simpa using (exp_log_nat q h0 5)
  have he4 : Complex.exp (4*(Real.log q:ℂ)) = (q:ℂ)^4 := by
    simpa using (exp_log_nat q h0 4)
  have he2 : Complex.exp (2*(Real.log q:ℂ)) = (q:ℂ)^2 := by
    simpa using (exp_log_nat q h0 2)
  have he3 : Complex.exp (3*(Real.log q:ℂ)) = (q:ℂ)^3 := by
    simpa using (exp_log_nat q h0 3)
  unfold ch1R
  rw [hroot,hbase,he5,he4,he2,he3]
  rw [R_product q h0 h1]
  unfold unit
  simp only [Complex.ofReal_mul,Complex.ofReal_div]
  rw [poch_cast q (q^5) h5,poch_cast (q^4) (q^5) h5,
    poch_cast (q^2) (q^5) h5,poch_cast (q^3) (q^5) h5]
  simp only [Complex.ofReal_pow]
  unfold qPochInf RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
  ring

/-- The real core of Entry 1.8.4: in the notation `u = R q`,
`v = R (q^2)`, `w = R (q^4)`, `k = u v^2`, `A = s1 q`,
`X = (1-k)/(1+k)`, `S = sqrt (1-k^2)`, `T = sqrt (1-4k-k^2)`,
one has `w = (X^(1/10) * 2 * k^(4/5))/(S+T)`. -/
private lemma key (u v w k A S T X : ℝ)
    (hu : 0 < u) (hk0 : 0 < k) (hk1 : k < 1)
    (hk_uv : k = u * v^2)
    (hP1 : v - u^2 = k * (v + u^2))
    (hL6 : u * A = u - w * (u^2 + v))
    (hE1 : A^2 = (1 - 4*k - k^2)/(1-k^2))
    (hpart : u = k^((1:ℝ)/5) * X^((2:ℝ)/5))
    (hX : X = (1-k)/(1+k))
    (hS : S = Real.sqrt (1-k^2))
    (hT : T = Real.sqrt (1 - 4*k - k^2))
    (hApos : 0 < A)
    (hk_le : k ≤ Real.sqrt 5 - 2) :
    w = (X^((1:ℝ)/10) * 2 * k^((4:ℝ)/5)) / (S+T) := by
  have hk2lt : k^2 < 1 := by nlinarith [hk0, hk1]
  have hS_nonneg : 0 ≤ 1 - k^2 := by linarith
  have hSpos : 0 < S := by rw [hS]; exact Real.sqrt_pos.2 (by linarith)
  have hS2 : S^2 = 1 - k^2 := by rw [hS]; exact Real.sq_sqrt hS_nonneg
  have hsqrt5_sq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hT_nonneg : 0 ≤ 1 - 4*k - k^2 := by
    have hfac : 1 - 4*k - k^2 =
        (Real.sqrt 5 - 2 - k) * (Real.sqrt 5 + k + 2) := by
      nlinarith [hsqrt5_sq]
    rw [hfac]
    exact mul_nonneg (by linarith) (by linarith)
  have hT_nonneg' : 0 ≤ T := by rw [hT]; exact Real.sqrt_nonneg _
  have hT2 : T^2 = 1 - 4*k - k^2 := by
    rw [hT]; exact Real.sq_sqrt hT_nonneg
  -- A*S = T and sqrt X * S = 1-k
  have hASsq : (A*S)^2 = T^2 := by
    rw [mul_pow, hE1, hS2, hT2]
    rw [div_mul_cancel₀ _ (by linarith : (1-k^2) ≠ 0)]
  have hAS : A*S = T :=
    (pow_left_inj₀ (mul_nonneg hApos.le hSpos.le) hT_nonneg'
      (by norm_num : (2:ℕ) ≠ 0)).mp hASsq
  have hXpos : 0 < X := by
    rw [hX]
    exact div_pos (by linarith) (by linarith)
  have hXSq : (Real.sqrt X)^2 = X := Real.sq_sqrt hXpos.le
  have hSXsq : (Real.sqrt X * S)^2 = (1-k)^2 := by
    rw [mul_pow, hXSq, hS2, hX]
    field_simp [show 1+k ≠ 0 by linarith]
    ring
  have hSX : Real.sqrt X * S = 1-k :=
    (pow_left_inj₀ (mul_nonneg (Real.sqrt_nonneg X) hSpos.le)
      (by linarith : 0 ≤ 1-k) (by norm_num : (2:ℕ) ≠ 0)).mp hSXsq
  -- the linear relation 2*u*w = (1-k)*(1-A)
  have h1 : (1-k)*(u^2+v) = 2*u^2 := by nlinarith [hP1]
  have h2 := congrArg (fun x => (1-k)*x) hL6
  have h2' : (1-k)*(u*A) = (1-k)*u - 2*u^2*w := by
    calc (1-k)*(u*A) = (1-k)*(u - w*(u^2+v)) := h2
      _ = (1-k)*u - w*((1-k)*(u^2+v)) := by ring
      _ = (1-k)*u - w*(2*u^2) := by rw [h1]
      _ = (1-k)*u - 2*u^2*w := by ring
  have h2uw : 2*u*w = (1-k)*(1-A) := by
    apply mul_left_cancel₀ hu.ne'
    calc u*(2*u*w) = 2*u^2*w := by ring
      _ = (1-k)*u - (1-k)*(u*A) := by linarith [h2']
      _ = u*((1-k)*(1-A)) := by ring
  -- multiply by S+T and use the two square-root identities
  have h1A : 1 - A = (S - T)/S := by
    rw [eq_div_iff hSpos.ne']
    rw [sub_mul, one_mul, hAS]
  have hstep3 : u*w*(S+T) = 2*k*Real.sqrt X := by
    calc u*w*(S+T) = (1/2)*(2*u*w)*(S+T) := by ring
      _ = (1/2)*((1-k)*(1-A))*(S+T) := by rw [h2uw]
      _ = (1/2)*((Real.sqrt X * S) * ((S-T)/S))*(S+T) := by rw [← hSX, h1A]
      _ = (1/2)*Real.sqrt X*(S-T)*(S+T) := by
            field_simp [hSpos.ne']
      _ = (1/2)*Real.sqrt X*(S^2 - T^2) := by ring
      _ = 2*k*Real.sqrt X := by
            have h4 : S^2 - T^2 = 4*k := by rw [hS2, hT2]; ring
            rw [h4]; ring
  -- the real-power identity
  have hkpow : k^((1:ℝ)/5) * k^((4:ℝ)/5) = k := by
    rw [← Real.rpow_add hk0]
    norm_num
  have hXpow : X^((2:ℝ)/5) * X^((1:ℝ)/10) = Real.sqrt X := by
    rw [← Real.rpow_add hXpos]
    rw [show (2:ℝ)/5 + 1/10 = 1/2 by norm_num]
    exact (Real.sqrt_eq_rpow X).symm
  have hstep4 : u * (X^((1:ℝ)/10) * 2 * k^((4:ℝ)/5)) = 2*k*Real.sqrt X := by
    calc u * (X^((1:ℝ)/10) * 2 * k^((4:ℝ)/5))
        = (k^((1:ℝ)/5) * X^((2:ℝ)/5)) *
            (X^((1:ℝ)/10) * 2 * k^((4:ℝ)/5)) := by rw [hpart]
      _ = 2 * (k^((1:ℝ)/5) * k^((4:ℝ)/5)) *
            (X^((2:ℝ)/5) * X^((1:ℝ)/10)) := by ring
      _ = 2*k*Real.sqrt X := by rw [hkpow, hXpow]
  have hSTpos : 0 < S + T := by linarith
  have hcancel : w*(S+T) = X^((1:ℝ)/10) * 2 * k^((4:ℝ)/5) := by
    have hEq : u * (w*(S+T)) = u * (X^((1:ℝ)/10) * 2 * k^((4:ℝ)/5)) := by
      rw [← mul_assoc, hstep3, hstep4]
    exact mul_left_cancel₀ hu.ne' hEq
  rw [eq_div_iff hSTpos.ne']
  exact hcancel

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
open scoped BigOperators Topology
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (hk : ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)).re ≤ Real.sqrt 5 - 2) :
    (ch1R ((4 * (Real.log q : ℂ)))) = (((((Real.rpow (((1 - ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2))) / (1 + ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2))))).re ((1 / 10) : ℝ) : ℝ) : ℂ) * 2) * ((Real.rpow (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2))).re ((4 / 5) : ℝ) : ℝ) : ℂ)) / ((ch1SquareRoot ((1 - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^
        2)) ^ 2)))) + (ch1SquareRoot (((1 - (4 * ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)))) - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2)))))) := by
  set u : ℝ := R q with hu_def
  set v : ℝ := R (q^2) with hv_def
  set w : ℝ := R (q^4) with hw_def
  set kk : ℝ := T1RRAnalytic.k q with hk_def
  set A : ℝ := RNotes.PartI.Chapter02.Entry_2_5_1.s1 q with hA_def
  set S : ℝ := Real.sqrt (1 - kk^2) with hS_def
  set T : ℝ := Real.sqrt (1 - 4*kk - kk^2) with hT_def
  set X : ℝ := (1-kk)/(1+kk) with hX_def
  have hR1 : ch1R (Real.log q : ℂ) = (u:ℂ) := by
    rw [hu_def]; exact e182_R_bridge q h0 h1
  have hR2 : ch1R (2 * (Real.log q : ℂ)) = (v:ℂ) := by
    rw [hv_def]; exact e191c_R2_bridge q h0 h1
  have hR4 : ch1R (4 * (Real.log q : ℂ)) = (w:ℂ) := by
    rw [hw_def]; exact e191c_R4_bridge q h0 h1
  have hkbridge : ch1R (Real.log q : ℂ) *
      (ch1R (2 * (Real.log q : ℂ)))^2 = (kk:ℂ) := by
    rw [hk_def]; exact e182_k_bridge q h0 h1
  have hKre : (ch1R (Real.log q : ℂ) *
      (ch1R (2 * (Real.log q : ℂ)))^2).re = kk := by
    rw [hkbridge]; simp
  have hXre : ((1 - (ch1R (Real.log q : ℂ) *
      (ch1R (2 * (Real.log q : ℂ)))^2)) /
      (1 + (ch1R (Real.log q : ℂ) *
      (ch1R (2 * (Real.log q : ℂ)))^2))).re = X := by
    rw [hkbridge]
    calc ((1 - (kk:ℂ))/(1 + (kk:ℂ))).re
        = (((1-kk)/(1+kk) : ℝ) : ℂ).re := by
            congr 1
            push_cast
            ring
      _ = (1-kk)/(1+kk) := Complex.ofReal_re _
      _ = X := hX_def.symm
  have hkpos : 0 < kk := by
    rw [hk_def]; exact T1RRAnalytic.k_pos q h0 h1
  have hklt : kk < 1 := by
    rw [hk_def]; exact T1RRAnalytic.k_lt_one q h0 h1
  have hS_nonneg : 0 ≤ 1 - kk^2 := by nlinarith [hkpos, hklt]
  have hk_le : kk ≤ Real.sqrt 5 - 2 := by
    rw [← hKre]; exact hk
  have hsqrt5_sq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hT_nonneg : 0 ≤ 1 - 4*kk - kk^2 := by
    have hfac : 1 - 4*kk - kk^2 =
        (Real.sqrt 5 - 2 - kk) * (Real.sqrt 5 + kk + 2) := by
      nlinarith [hsqrt5_sq]
    rw [hfac]
    exact mul_nonneg (by linarith) (by linarith)
  have hSqrt1 : ch1SquareRoot (1 - (kk:ℂ)^2) = (S:ℂ) := by
    have h : (1 - (kk:ℂ)^2) = ((1 - kk^2 : ℝ):ℂ) := by push_cast; ring
    rw [h, hS_def]
    exact e191c_sqrt (1-kk^2) hS_nonneg
  have hSqrt2 : ch1SquareRoot (1 - 4*(kk:ℂ) - (kk:ℂ)^2) = (T:ℂ) := by
    have h : (1 - 4*(kk:ℂ) - (kk:ℂ)^2) =
        ((1 - 4*kk - kk^2 : ℝ):ℂ) := by push_cast; ring
    rw [h, hT_def]
    exact e191c_sqrt (1 - 4*kk - kk^2) hT_nonneg
  have hP1' : v - u^2 = kk*(v + u^2) := by
    rw [hv_def, hu_def, hk_def]
    change R (q^2) - (R q)^2 = R q * R (q^2)^2 * (R (q^2) + (R q)^2)
    exact e191c_P1 q h0 h1
  have hL6' : u*A = u - w*(u^2+v) := by
    rw [hu_def, hv_def, hw_def, hA_def]
    exact e191c_L6 q h0 h1
  have hE1' : A^2 = (1 - 4*kk - kk^2)/(1-kk^2) := by
    rw [hA_def, hk_def]
    exact e191c_E1 q h0 h1
  have hpart' : u = kk^((1:ℝ)/5) * X^((2:ℝ)/5) := by
    rw [hu_def, hk_def, hX_def]
    exact T1RRAnalytic.part01 q h0 h1
  have hk_uv : kk = u*v^2 := by
    rw [hk_def, hu_def, hv_def]
    rfl
  have hApos : 0 < A := by
    rw [hA_def]
    exact RNotes.PartI.Chapter02.Entry_2_5_1.s1_pos251 q h0 h1
  have hkey := key u v w kk A S T X (T1RRAnalytic.R_pos q h0 h1)
    hkpos hklt hk_uv hP1' hL6' hE1' hpart' rfl rfl rfl hApos hk_le
  rw [hR4, hXre, hKre, hkbridge, hSqrt1, hSqrt2, hkey]
  simp only [Real.rpow_eq_pow, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_ofNat]
