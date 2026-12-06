-- Prove2me | Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
-- name    : RNotes_PartI_Chapter03_RRThetaBridge
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:16:18.205587+00:00
-- url     : https://prove2.me/theorems/8f1a029b-1622-5e3e-8238-ec95444a7a99
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.RRThetaBridge
-- statement:
--   Support module `RNotes.PartI.Chapter03.RRThetaBridge` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 31 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.RRThetaBridge of the rnote repository at 70aab5fc.

import Definitions.hex_22.hex_82.Def_RNotes_PartI_Chapter03_RRConvergentBridge
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter03.RRThetaBridge

open RNotes
open Filter
open scoped Topology BigOperators

-- Chapter02 and Chapter03 both define cfTail; use qualified names
-- where they are relevant.
open RNotes.PartI.Chapter03 (F G H poch)
open RNotes.PartI.Chapter03.Entry_3_2_2
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotes.PartI.Chapter02 (R S qPochR qPochR_pos qPochR_ne_zero
  qPochR_multipliable R_eq_of_tendsto S_eq_of_tendsto)

private theorem norm_pow_lt_one' (q : ℂ) (hq : ‖q‖ < 1)
    (N : ℕ) (hN : N ≠ 0) : ‖q ^ N‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hN

private theorem abs_pow_lt_one' (q : ℝ) (hq : |q| < 1)
    (N : ℕ) (hN : N ≠ 0) : |q ^ N| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg q) hq hN

private theorem real_norm_disk (q : ℝ) (hq : |q| < 1) :
    ‖(q : ℂ)‖ < 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hq

/-! ## Jacobi theta functions, sign and normalization -/

/-- The signed bilateral theta function in direct f(a,b) notation. -/
noncomputable def thetaC (q σ : ℂ) (N j : ℕ) : ℂ :=
  ramanujanTheta (σ * q^j) (σ * q^(N-j))

/-- Integer exponent, matching the lattice's expo at 0<j<N. -/
def thetaExpo (N j : ℕ) (n : ℤ) : ℤ :=
  (j : ℤ) * thetaForwardInteger n +
    ((N : ℤ) - (j : ℤ)) * thetaBackwardInteger n

theorem twice_thetaExpo (N j : ℕ) (n : ℤ) :
    2 * thetaExpo N j n =
      (N : ℤ)*n^2 + (2*(j : ℤ)-(N : ℤ))*n := by
  unfold thetaExpo
  calc
    _ = (j : ℤ)*(2*thetaForwardInteger n) +
          ((N : ℤ)-(j : ℤ))*(2*thetaBackwardInteger n) := by ring
    _ = _ := by
      rw [two_mul_thetaForwardInteger, two_mul_thetaBackwardInteger]
      ring

private theorem sign_nonzero (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) :
    σ ≠ 0 := by
  rcases hσ with h | h <;> rw [h] <;> norm_num

private theorem signed_parameters_mul (q σ : ℂ) (N j : ℕ)
    (hσ : σ = 1 ∨ σ = -1) (hj : j ≤ N) :
    (σ*q^j)*(σ*q^(N-j)) = q^N := by
  have hss : σ*σ = 1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  calc
    (σ*q^j)*(σ*q^(N-j)) =
        (σ*σ)*(q^j*q^(N-j)) := by ring
    _ = q^N := by rw [hss, one_mul, ← pow_add, Nat.add_sub_of_le hj]

/-- The exact series summand used by the lattice reindexing. -/
theorem thetaTerm_eq_zpow (q σ : ℂ) (N j : ℕ) (n : ℤ)
    (hq0 : q ≠ 0) (hσ : σ = 1 ∨ σ = -1) (hj : j ≤ N) :
    ramanujanThetaTerm (σ*q^j) (σ*q^(N-j)) n =
      σ^n * q^(thetaExpo N j n) := by
  have hs0 := sign_nonzero σ hσ
  have hs2 : σ^(2 : ℤ) = 1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  let a := thetaForwardInteger n
  let b := thetaBackwardInteger n
  have hab : a+b = n+2*b := by
    dsimp [a,b]
    have h := thetaForwardInteger_sub_backwardInteger n
    omega
  have hsign : σ^(a+b) = σ^n := by
    rw [hab, zpow_add₀ hs0, zpow_mul, hs2, one_zpow, mul_one]
  have hqj : (q^j)^a = q^((j : ℤ)*a) := by
    rw [zpow_mul, zpow_natCast]
  have hqk : (q^(N-j))^b = q^(((N : ℤ)-(j : ℤ))*b) := by
    have hcast : ((N-j : ℕ) : ℤ) = (N : ℤ)-(j : ℤ) := by
      exact Int.ofNat_sub hj
    rw [← hcast, zpow_mul, zpow_natCast]
  calc
    ramanujanThetaTerm (σ*q^j) (σ*q^(N-j)) n =
        (σ*q^j)^a * (σ*q^(N-j))^b := by
      unfold ramanujanThetaTerm
      dsimp [a,b]
      rw [← thetaForwardExponent_cast n, ← thetaBackwardExponent_cast n]
      simp only [zpow_natCast]
    _ = σ^(a+b) * q^(thetaExpo N j n) := by
      rw [mul_zpow, mul_zpow, hqj, hqk]
      change (σ^a*q^((j : ℤ)*a)) *
          (σ^b*q^(((N : ℤ)-(j : ℤ))*b)) =
        σ^(a+b) * q^((j : ℤ)*a+((N : ℤ)-(j : ℤ))*b)
      rw [zpow_add₀ hs0, zpow_add₀ hq0]
      ring
    _ = σ^n * q^(thetaExpo N j n) := by rw [hsign]

theorem thetaC_eq_tsum (q σ : ℂ) (N j : ℕ)
    (hq0 : q ≠ 0) (hσ : σ = 1 ∨ σ = -1) (hj : j ≤ N) :
    thetaC q σ N j = ∑' n : ℤ, σ^n*q^(thetaExpo N j n) := by
  unfold thetaC ramanujanTheta
  exact tsum_congr (fun n => thetaTerm_eq_zpow q σ N j n hq0 hσ hj)

theorem thetaC_summable (q σ : ℂ) (N j : ℕ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hσ : σ = 1 ∨ σ = -1) (hN : N ≠ 0) (hj : j ≤ N) :
    Summable (fun n : ℤ => σ^n*q^(thetaExpo N j n)) := by
  have hprod := signed_parameters_mul q σ N j hσ hj
  have hn : ‖(σ*q^j)*(σ*q^(N-j))‖ < 1 := by
    rw [hprod]
    exact norm_pow_lt_one' q hq N hN
  have hs := thetaSummable_of_norm_mul_lt_one
    (σ*q^j) (σ*q^(N-j)) hn
  change Summable (ramanujanThetaTerm (σ*q^j) (σ*q^(N-j))) at hs
  exact hs.congr (fun n => thetaTerm_eq_zpow q σ N j n hq0 hσ hj)

/-- Jacobi triple product with the signs and base used by the degree-two lattice. -/
theorem thetaC_eq_product (q σ : ℂ) (N j : ℕ)
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hσ : σ = 1 ∨ σ = -1) (hN : N ≠ 0) (hj : j ≤ N) :
    thetaC q σ N j =
      poch (-σ*q^j) (q^N) * poch (-σ*q^(N-j)) (q^N) *
        poch (q^N) (q^N) := by
  have hs := sign_nonzero σ hσ
  have ha : σ*q^j ≠ 0 := mul_ne_zero hs (pow_ne_zero _ hq0)
  have hb : σ*q^(N-j) ≠ 0 := mul_ne_zero hs (pow_ne_zero _ hq0)
  have hp := signed_parameters_mul q σ N j hσ hj
  have hn : ‖(σ*q^j)*(σ*q^(N-j))‖ < 1 := by
    rw [hp]
    exact norm_pow_lt_one' q hq N hN
  unfold thetaC
  rw [ramanujanTheta_eq_thetaProduct _ _ ha hb hn,
      ramanujanThetaProduct, hp]
  simp only [neg_mul]

/-! ## Product transport through the real embedding -/

/-- A convergent real q-Pochhammer product has the same complex value.
No nonvanishing of individual factors is needed for this cast. -/
theorem qPochR_cast (a q : ℝ) (hq : |q| < 1) :
    (qPochR a q : ℂ) = poch (a : ℂ) (q : ℂ) := by
  have hm := (qPochR_multipliable a q hq).map_tprod
    Complex.ofRealHom Complex.continuous_ofReal
  calc
    (qPochR a q : ℂ) =
        ∏' n : ℕ, Complex.ofRealHom (1-a*q^n) := by
      exact hm
    _ = poch (a : ℂ) (q : ℂ) := by
      unfold poch qPochhammerInfinity
      apply tprod_congr
      intro n
      simp only [qPochhammerFactor, Complex.ofRealHom_eq_coe,
        Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_pow]

/-- Real theta value with no independent convergence or branch convention. -/
noncomputable def thetaR (q σ : ℝ) (N j : ℕ) : ℝ :=
  (thetaC (q : ℂ) (σ : ℂ) N j).re

theorem thetaR_eq_product (q σ : ℝ) (N j : ℕ)
    (hq0 : q ≠ 0) (hq : |q| < 1)
    (hσ : σ = 1 ∨ σ = -1) (hN : N ≠ 0) (hj : j ≤ N) :
    thetaR q σ N j =
      qPochR (-σ*q^j) (q^N) * qPochR (-σ*q^(N-j)) (q^N) *
        qPochR (q^N) (q^N) := by
  have hqN := abs_pow_lt_one' q hq N hN
  have hc0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hs : (σ : ℂ) = 1 ∨ (σ : ℂ) = -1 := by
    rcases hσ with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have h1 := qPochR_cast (-σ*q^j) (q^N) hqN
  have h2 := qPochR_cast (-σ*q^(N-j)) (q^N) hqN
  have h3 := qPochR_cast (q^N) (q^N) hqN
  push_cast at h1 h2 h3
  have h := thetaC_eq_product (q : ℂ) (σ : ℂ) N j
    hc0 (real_norm_disk q hq) hs hN hj
  rw [← h1, ← h2, ← h3] at h
  simpa only [thetaR, ← Complex.ofReal_mul, Complex.ofReal_re] using
    congrArg Complex.re h

/-! ## The RR unit product from Entry 3.2.2 and the actual CF convergence -/

noncomputable def rrUnitC (q : ℂ) : ℂ :=
  (poch q (q^5) * poch (q^4) (q^5)) /
    (poch (q^2) (q^5) * poch (q^3) (q^5))

/-- Same expression as RRUnitBridge.rrUnit in the existing real file. -/
noncomputable def rrUnitR (q : ℝ) : ℝ :=
  (qPochR q (q^5) * qPochR (q^4) (q^5)) /
    (qPochR (q^2) (q^5) * qPochR (q^3) (q^5))

theorem H_div_G_eq_rrUnitC (q : ℂ) (hq : ‖q‖ < 1) :
    H q / G q = rrUnitC q := by
  rw [entry_3_2_2_H q hq, entry_3_2_2_G q hq, rrUnitC]
  -- In a field, (1/B)/(1/A)=A/B, even as a totalized identity.
  simp only [div_eq_mul_inv, one_mul, inv_inv]
  ring

/-- Essential bridge: this calls the existing convergence theorem. -/
theorem F_eq_rrUnitC (q : ℂ) (hq : ‖q‖ < 1) :
    F q = rrUnitC q := by
  rw [F_eq_H_div_G q hq, H_div_G_eq_rrUnitC q hq]

theorem rrUnitR_cast (q : ℝ) (hq : |q| < 1) :
    (rrUnitR q : ℂ) = rrUnitC (q : ℂ) := by
  have h5 := abs_pow_lt_one' q hq 5 (by decide)
  have h1 := qPochR_cast q (q^5) h5
  have h2 := qPochR_cast (q^2) (q^5) h5
  have h3 := qPochR_cast (q^3) (q^5) h5
  have h4 := qPochR_cast (q^4) (q^5) h5
  push_cast at h1 h2 h3 h4
  unfold rrUnitR rrUnitC
  push_cast
  rw [h1,h2,h3,h4]

theorem H_div_G_ofReal_eq_rrUnit (q : ℝ) (hq : |q| < 1) :
    H (q : ℂ) / G (q : ℂ) = (rrUnitR q : ℂ) := by
  rw [H_div_G_eq_rrUnitC (q : ℂ) (real_norm_disk q hq),
      rrUnitR_cast q hq]

theorem rrUnitR_pos (q : ℝ) (hq : |q| < 1) :
    0 < rrUnitR q := by
  have h5 := abs_pow_lt_one' q hq 5 (by decide)
  exact div_pos
    (mul_pos (qPochR_pos q (q^5) hq h5)
      (qPochR_pos (q^4) (q^5)
        (abs_pow_lt_one' q hq 4 (by decide)) h5))
    (mul_pos (qPochR_pos (q^2) (q^5)
        (abs_pow_lt_one' q hq 2 (by decide)) h5)
      (qPochR_pos (q^3) (q^5)
        (abs_pow_lt_one' q hq 3 (by decide)) h5))

/-- The literal real positive-root Rogers fraction, not a replacement def. -/
theorem R_eq_rrUnit (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    R q = q^((1 : ℝ)/5) * rrUnitR q := by
  have habs : |q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have hr := R_eq_of_tendsto
    (rrApprox_tendsto_real_H_div_G q hq0 hq1)
  rw [H_div_G_ofReal_eq_rrUnit q habs, Complex.ofReal_re] at hr
  exact hr

/-- Signed real fifth-root normalization, using srApprox. -/
theorem S_eq_rrUnit (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    S q = q^((1 : ℝ)/5) * rrUnitR (-q) := by
  have habs : |-q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have hprod := H_div_G_ofReal_eq_rrUnit (-q) habs
  rw [Complex.ofReal_neg] at hprod
  have hs := S_eq_of_tendsto
    (srApprox_tendsto_real_H_div_G q hq0 hq1)
  rw [hprod, Complex.ofReal_re] at hs
  exact hs

theorem R_pos_from_product (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < R q := by
  rw [R_eq_rrUnit q hq0 hq1]
  exact mul_pos (Real.rpow_pos_of_pos hq0 _)
    (rrUnitR_pos q (by simpa [abs_of_pos hq0] using hq1))

/-! ## Theta quotient for the RR unit -/

theorem rrUnitR_eq_thetaRatio (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    rrUnitR q = thetaR q (-1) 5 1 / thetaR q (-1) 5 2 := by
  have habs : |q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have h5 := abs_pow_lt_one' q habs 5 (by decide)
  have hE : qPochR (q^5) (q^5) ≠ 0 :=
    qPochR_ne_zero _ _ h5 h5
  have hB2 : qPochR (q^2) (q^5) ≠ 0 :=
    qPochR_ne_zero _ _ (abs_pow_lt_one' q habs 2 (by decide)) h5
  have hB3 : qPochR (q^3) (q^5) ≠ 0 :=
    qPochR_ne_zero _ _ (abs_pow_lt_one' q habs 3 (by decide)) h5
  have ht1 := thetaR_eq_product q (-1) 5 1 hq0.ne' habs
    (Or.inr rfl) (by decide) (by decide)
  have ht2 := thetaR_eq_product q (-1) 5 2 hq0.ne' habs
    (Or.inr rfl) (by decide) (by decide)
  norm_num at ht1 ht2
  rw [ht1,ht2,rrUnitR]
  field_simp [hE,hB2,hB3] <;> ring

theorem R_eq_thetaRatio (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    R q = q^((1 : ℝ)/5) *
      (thetaR q (-1) 5 1 / thetaR q (-1) 5 2) := by
  rw [R_eq_rrUnit q hq0 hq1, rrUnitR_eq_thetaRatio q hq0 hq1]

/-! ## Exact hTheta pair consumed by Entry_3_2_10 -/

theorem fifth_root_sq (q : ℝ) (hq0 : 0 < q) :
    (q^ (2 : ℕ)) ^ ((1 : ℝ)/5) = q^((2 : ℝ)/5) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
  norm_num

theorem R_eq_P5 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    R q = q^((1 : ℝ)/5) *
      (qPochR q (q^5) * qPochR (q^4) (q^5)) /
      (qPochR (q^2) (q^5) * qPochR (q^3) (q^5)) := by
  rw [R_eq_rrUnit q hq0 hq1, rrUnitR]
  simp only [div_eq_mul_inv, mul_assoc]

theorem R_sq_eq_P10 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    R (q^2) = q^((2 : ℝ)/5) *
      (qPochR (q^2) (q^10) * qPochR (q^8) (q^10)) /
      (qPochR (q^4) (q^10) * qPochR (q^6) (q^10)) := by
  have h2 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have h := R_eq_P5 (q^2) (pow_pos hq0 _) h2
  rw [fifth_root_sq q hq0,
      show (q^2)^5 = q^10 by ring,
      show (q^2)^4 = q^8 by ring,
      show (q^2)^2 = q^4 by ring,
      show (q^2)^3 = q^6 by ring] at h
  exact h

theorem RR_product_bridge (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    R q = q^((1 : ℝ)/5) *
      (qPochR q (q^5) * qPochR (q^4) (q^5)) /
      (qPochR (q^2) (q^5) * qPochR (q^3) (q^5)) ∧
    R (q^2) = q^((2 : ℝ)/5) *
      (qPochR (q^2) (q^10) * qPochR (q^8) (q^10)) /
      (qPochR (q^4) (q^10) * qPochR (q^6) (q^10)) :=
  ⟨R_eq_P5 q hq0 hq1, R_sq_eq_P10 q hq0 hq1⟩

end RNotes.PartI.Chapter03.RRThetaBridge


