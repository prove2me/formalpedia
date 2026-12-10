-- Prove2me | Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
-- name    : RNotes_P2M_PartI_cubic_cf_theta_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T03:59:23.265306+00:00
-- url     : https://prove2.me/theorems/734c307d-71aa-5d29-ad14-d945bf2d34be
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_theta
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_theta` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 36 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_theta of the rnote repository at 84838065.

import Definitions.hex_0d.hex_01.Def_RNotes_P2M_PartI_cubic_cf_dissection_r3
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

set_option maxHeartbeats 1000000

open Filter Topology
open scoped BigOperators

namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open RNotes.PartI.Chapter03.RRThetaBridge (qPochR_cast)

noncomputable section

/-- The bilateral theta series `φ(x) = ∑_{n∈Z} x^{n²}` over `ℂ`. -/
noncomputable def phi (x : ℂ) : ℂ := ∑' n : ℤ, x ^ (n^2 : ℤ)

/-- The bilateral theta series over `ℝ`. -/
noncomputable def phiR (x : ℝ) : ℝ := ∑' n : ℤ, x ^ (n^2 : ℤ)

lemma phi_ofReal (x : ℝ) : phi (x : ℂ) = (phiR x : ℂ) := by
  unfold phi phiR
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp

/-- The bijection `n ↦ (n / 3, n % 3)` between `ℤ` and `ℤ × Fin 3`. -/
def intEquivProdFin3 : ℤ ≃ ℤ × Fin 3 where
  toFun n := (n / 3, ⟨(n % 3).toNat, by
    have h := Int.emod_lt_of_pos n (by norm_num : (0:ℤ) < 3)
    have h0 := Int.emod_nonneg n (by norm_num : (3:ℤ) ≠ 0)
    have hto : (((n % 3).toNat : ℕ) : ℤ) = n % 3 := Int.toNat_of_nonneg h0
    omega⟩)
  invFun p := 3 * p.1 + ((p.2 : ℕ) : ℤ)
  left_inv n := by
    have h := Int.emod_add_mul_ediv n 3
    have h0 := Int.emod_nonneg n (by norm_num : (3:ℤ) ≠ 0)
    have hto : (((n % 3).toNat : ℕ) : ℤ) = n % 3 := Int.toNat_of_nonneg h0
    simp only
    omega
  right_inv p := by
    obtain ⟨k, i⟩ := p
    have hi : (i:ℤ) < 3 := by exact_mod_cast i.isLt
    have hi0 : 0 ≤ (i:ℤ) := by exact_mod_cast i.zero_le
    have hdiv : (3 * k + (i:ℤ)) / 3 = k := by
      have h1 : (3 * k + (i:ℤ)) / 3 = ((i:ℤ) + 3*k) / 3 := by ring_nf
      rw [h1, Int.add_mul_ediv_left _ _ (by norm_num : (3:ℤ) ≠ 0)]
      have : (i:ℤ) / 3 = 0 := Int.ediv_eq_zero_of_lt hi0 hi
      rw [this, zero_add]
    have hmod : (3 * k + (i:ℤ)) % 3 = (i:ℤ) := by
      have h1 : (3 * k + (i:ℤ)) % 3 = ((i:ℤ) + 3*k) % 3 := by ring_nf
      rw [h1, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt hi0 hi
    have hto : (((3 * k + (i:ℤ)) % 3).toNat : ℤ) = (i:ℤ) := by
      rw [hmod]
      exact Int.toNat_of_nonneg hi0
    apply Prod.ext
    · exact hdiv
    · apply Fin.ext
      simp only
      exact_mod_cast hto

/-- Summability of `r^{n²}` for `0 < r < 1`. -/
lemma summable_zpow_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℤ => r ^ (n^2 : ℤ)) := by
  have hgeo : Summable (fun n : ℕ => r ^ n) := by
    simpa [Real.norm_eq_abs, abs_of_pos hr0] using
      (summable_geometric_of_norm_lt_one (x := r) (by simpa [Real.norm_eq_abs, abs_of_pos hr0] using hr1))
  have h1 : Summable (fun n : ℕ => r ^ (((n : ℤ)^2 : ℤ))) := by
    refine hgeo.of_norm_bounded ?_
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (zpow_nonneg hr0.le _)]
    have hcast : (((n : ℤ)^2 : ℤ)) = ((n^2 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, zpow_natCast]
    exact pow_le_pow_of_le_one hr0.le hr1.le (by nlinarith [Nat.zero_le n])
  have h2 : Summable (fun n : ℕ => r ^ (((-(n+1) : ℤ)^2 : ℤ))) := by
    refine hgeo.of_norm_bounded ?_
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (zpow_nonneg hr0.le _)]
    have hcast : (((-(n+1) : ℤ)^2 : ℤ)) = (((n+1)^2 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, zpow_natCast]
    exact pow_le_pow_of_le_one hr0.le hr1.le (by nlinarith [Nat.zero_le n])
  exact Summable.of_nat_of_neg_add_one h1 h2

/-- Lemma 74: summability and positivity of the real theta series. -/
lemma phiR_summable_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun n : ℤ => x ^ (n^2 : ℤ)) ∧ 0 < phiR x := by
  have hs := summable_zpow_sq hx0 hx1
  have hpos : 0 < phiR x := by
    unfold phiR
    exact hs.tsum_pos (fun n => zpow_nonneg hx0.le _) 0 (by simp)
  exact ⟨hs, hpos⟩

/-- Summability of the complex theta series. -/
lemma phi_summable {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    Summable (fun n : ℤ => x ^ (n^2 : ℤ)) := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hsum : Summable (fun n : ℤ => ‖x‖ ^ (n^2 : ℤ)) :=
    summable_zpow_sq hnorm hx
  refine hsum.of_norm_bounded ?_
  intro n
  rw [norm_zpow]

/-- The residue sum `cubicS(x) = ∑_{m∈Z} x^{9m²+6m}`. -/
noncomputable def cubicS (x : ℂ) : ℂ := ∑' m : ℤ, x ^ (9*m*m + 6*m : ℤ)

/-- The map `k ↦ -k-1` on `ℤ`. -/
def negOneEquiv : ℤ ≃ ℤ where
  toFun k := -k - 1
  invFun k := -k - 1
  left_inv k := by ring
  right_inv k := by ring

lemma nine_sq_add_six_nonneg (k : ℤ) : 0 ≤ 9*k*k + 6*k := by
  have h : 9*k*k + 6*k = k*k + 2*k*(4*k+3) := by ring
  rw [h]
  by_cases hk : 0 ≤ k
  · have h1 : 0 ≤ 2*k*(4*k+3) := mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg k]
  · have hk' : k ≤ -1 := by omega
    have h1 : 0 ≤ 2*k*(4*k+3) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith [sq_nonneg k]

/-- Summability of the residue sum `∑ x^{9k²+6k}`. -/
lemma summable_residue_sum (x : ℂ) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    Summable (fun k : ℤ => x ^ (9*k*k + 6*k : ℤ)) := by
  have hnorm : Summable (fun k : ℤ => ‖x‖ ^ (k^2 : ℤ)) :=
    summable_zpow_sq (norm_pos_iff.mpr hx0) hx
  refine hnorm.of_norm_bounded ?_
  intro k
  rw [norm_zpow]
  apply zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr hx0) hx.le
  have h : k^2 ≤ 9*k*k + 6*k := by
    have h0 := nine_sq_add_six_nonneg k
    nlinarith
  exact h

/-- `∑ x^{9k²} = φ(x^9)`. -/
lemma tsum_nine_sq (x : ℂ) :
    (∑' k : ℤ, x ^ (9*k*k : ℤ)) = phi (x^9) := by
  unfold phi
  apply tsum_congr
  intro k
  rw [show x ^ (9*k*k : ℤ) = (x^9) ^ (k^2 : ℤ) by
    rw [← zpow_natCast x 9, ← zpow_mul]
    congr 1
    push_cast
    ring]

/-- `∑ x^{9k²+6k+1} = x * cubicS(x)`. -/
lemma tsum_residue_shift (x : ℂ) :
    (∑' k : ℤ, x ^ (9*k*k+6*k+1 : ℤ)) = x * cubicS x := by
  unfold cubicS
  rw [show (∑' k : ℤ, x ^ (9*k*k+6*k+1 : ℤ)) = ∑' k : ℤ, x * x ^ (9*k*k+6*k : ℤ) by
    apply tsum_congr
    intro k
    have hnonneg : 0 ≤ 9*k*k + 6*k := nine_sq_add_six_nonneg k
    rw [← zpow_add_of_nonneg_complex hnonneg (by norm_num : (0:ℤ) ≤ 1)]
    rw [zpow_one, mul_comm]]
  rw [tsum_mul_left]

/-- `∑ x^{9k²+12k+4} = x * cubicS(x)`. -/
lemma tsum_residue_shift2 (x : ℂ) :
    (∑' k : ℤ, x ^ (9*k*k+12*k+4 : ℤ)) = x * cubicS x := by
  rw [← negOneEquiv.tsum_eq (fun k : ℤ => x ^ (9*k*k+12*k+4 : ℤ))]
  change (∑' c : ℤ, x ^ (9 * (-c - 1) * (-c - 1) + 12 * (-c - 1) + 4 : ℤ)) = x * cubicS x
  rw [show (∑' c : ℤ, x ^ (9 * (-c - 1) * (-c - 1) + 12 * (-c - 1) + 4 : ℤ)) =
      ∑' k : ℤ, x ^ (9*k*k+6*k+1 : ℤ) by
    apply tsum_congr
    intro m
    congr 1
    ring]
  exact tsum_residue_shift x

/-- `φ(x) = f(x,x)` for `x ≠ 0`. -/
lemma phi_eq_theta (x : ℂ) (hx : x ≠ 0) :
    phi x = RNotes.ramanujanTheta x x := by
  unfold phi RNotes.ramanujanTheta
  apply tsum_congr
  intro n
  rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq x x x hx hx (by ring) n,
    div_self hx, one_zpow, one_mul]

/-- `cubicS(x) = f(x³,x¹⁵)` for `x ≠ 0`. -/
lemma S_eq_theta (x : ℂ) (hx : x ≠ 0) :
    cubicS x = RNotes.ramanujanTheta (x^3) (x^15) := by
  unfold cubicS RNotes.ramanujanTheta
  rw [← (Equiv.neg ℤ).tsum_eq (fun m : ℤ => RNotes.ramanujanThetaTerm (x^3) (x^15) m)]
  apply tsum_congr
  intro m
  change x ^ (9*m*m+6*m : ℤ) = RNotes.ramanujanThetaTerm (x^3) (x^15) (-m)
  rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq (x^3) (x^15) (x^9)
    (pow_ne_zero 3 hx) (pow_ne_zero 15 hx) (by ring) (-m)]
  have h1 : x^3 / x^9 = x^(-6 : ℤ) := by
    have h3 : x^3 = x^(3:ℤ) := (zpow_natCast x 3).symm
    have h9 : x^9 = x^(9:ℤ) := (zpow_natCast x 9).symm
    rw [h3, h9, ← zpow_sub₀ hx (3:ℤ) (9:ℤ)]
    norm_num
  rw [h1]
  rw [← zpow_natCast x 9]
  rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ hx]
  congr 1
  ring

/-- Lemma 76: the product ratio `cubicS(x)/φ(x^9) = H(-x^3)`. -/
lemma S_ratio (x : ℂ) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    cubicS x / phi (x^9) = H (-(x^3)) := by
  have hx9 : x^9 ≠ 0 := pow_ne_zero 9 hx0
  have hx3 : x^3 ≠ 0 := pow_ne_zero 3 hx0
  have hx3norm : ‖x^3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  rw [S_eq_theta x hx0, phi_eq_theta (x^9) hx9]
  have hprod1 : RNotes.ramanujanTheta (x^3) (x^15) =
      RNotes.qPochhammerInfinity (-x^3) (x^18) * RNotes.qPochhammerInfinity (-x^15) (x^18) *
        RNotes.qPochhammerInfinity (x^18) (x^18) := by
    rw [RNotes.ramanujanTheta_eq_thetaProduct (x^3) (x^15) hx3 (pow_ne_zero 15 hx0) (by
      rw [show (x^3)*(x^15) = x^18 by ring, norm_pow]
      exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num))]
    simp only [RNotes.ramanujanThetaProduct]
    ring
  have hprod2 : RNotes.ramanujanTheta (x^9) (x^9) =
      RNotes.qPochhammerInfinity (-x^9) (x^18)^2 * RNotes.qPochhammerInfinity (x^18) (x^18) := by
    rw [RNotes.ramanujanTheta_eq_thetaProduct (x^9) (x^9) hx9 hx9 (by
      rw [show (x^9)*(x^9) = x^18 by ring, norm_pow]
      exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num))]
    simp only [RNotes.ramanujanThetaProduct]
    ring
  rw [hprod1, hprod2]
  rw [H_eq_T_div_Phi (-(x^3)) (neg_ne_zero.mpr hx3) (by simpa using hx3norm)]
  have hT := S1_bilateral_JTP (-(x^3)) (neg_ne_zero.mpr hx3) (by simpa using hx3norm)
  have hPhi := S0_bilateral_JTP (-(x^3)) (neg_ne_zero.mpr hx3) (by simpa using hx3norm)
  unfold cubicT Phi
  rw [hT, hPhi]
  have e1 : (-(x^3))^6 = x^18 := by ring
  have e2 : (-(x^3))^5 = -x^15 := by ring
  have e3 : (-(x^3))^3 = -x^9 := by ring
  rw [e1, e2, e3]
  ring

/-- Lemma 75: the three-dissection of `φ`. -/
lemma phi_three_dissection (x : ℂ) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    phi x = phi (x^9) + 2*x*cubicS x := by
  have hsum : Summable (fun n : ℤ => x ^ (n^2 : ℤ)) := phi_summable hx0 hx
  have hsum_prod : Summable (fun p : ℤ × Fin 3 => x ^ (((3*p.1 + (p.2:ℤ))^2 : ℤ))) :=
    hsum.comp_injective intEquivProdFin3.symm.injective
  have hleft : ∀ n : ℤ, 3 * (intEquivProdFin3 n).1 + ((intEquivProdFin3 n).2 : ℤ) = n := by
    intro n
    have h := intEquivProdFin3.left_inv n
    simpa [intEquivProdFin3] using h
  have h1 : phi x = ∑' p : ℤ × Fin 3, x ^ (((3*p.1 + (p.2:ℤ))^2 : ℤ)) := by
    unfold phi
    rw [← intEquivProdFin3.tsum_eq (fun p : ℤ × Fin 3 => x ^ (((3*p.1 + (p.2:ℤ))^2 : ℤ)))]
    apply tsum_congr
    intro n
    rw [hleft n]
  rw [h1, hsum_prod.tsum_prod]
  have hfin : ∀ k : ℤ, (∑' i : Fin 3, x ^ (((3*k + (i:ℤ))^2 : ℤ))) =
      x^(9*k*k) + x^(9*k*k+6*k+1) + x^(9*k*k+12*k+4) := by
    intro k
    rw [tsum_fintype]
    simp [Fin.sum_univ_succ]
    ring_nf
  simp_rw [hfin]
  have hA : Summable (fun k : ℤ => x ^ (9*k*k : ℤ)) := by
    have hx9 : x^9 ≠ 0 := pow_ne_zero 9 hx0
    have hx9norm : ‖x^9‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
    have h := phi_summable hx9 hx9norm
    have h' : (fun k : ℤ => x ^ (9*k*k : ℤ)) = (fun k : ℤ => (x^9) ^ (k^2 : ℤ)) := by
      funext k
      rw [show x ^ (9*k*k : ℤ) = (x^9) ^ (k^2 : ℤ) by
        rw [← zpow_natCast x 9, ← zpow_mul]
        congr 1
        push_cast
        ring]
    rw [h']
    exact h
  have hB : Summable (fun k : ℤ => x ^ (9*k*k+6*k+1 : ℤ)) := by
    have h := (summable_residue_sum x hx0 hx).mul_left x
    have h' : (fun k : ℤ => x ^ (9*k*k+6*k+1 : ℤ)) = (fun k : ℤ => x * x ^ (9*k*k+6*k : ℤ)) := by
      funext k
      have hnonneg : 0 ≤ 9*k*k + 6*k := nine_sq_add_six_nonneg k
      rw [← zpow_add_of_nonneg_complex hnonneg (by norm_num : (0:ℤ) ≤ 1)]
      rw [zpow_one, mul_comm]
    rw [h']
    exact h
  have hC : Summable (fun k : ℤ => x ^ (9*k*k+12*k+4 : ℤ)) := by
    have h := hB.comp_injective negOneEquiv.injective
    refine h.congr ?_
    intro k
    show x ^ (9*(-k-1)*(-k-1)+6*(-k-1)+1 : ℤ) = x ^ (9*k*k+12*k+4 : ℤ)
    congr 1
    ring
  rw [(hA.add hB).tsum_add hC, hA.tsum_add hB]
  rw [tsum_nine_sq, tsum_residue_shift, tsum_residue_shift2]
  ring

/-- `φ(exp(-πz))` as a Gaussian sum. -/
lemma phiR_exp_eq (z : ℝ) :
    phiR (Real.exp (-Real.pi * z)) = ∑' n : ℤ, Real.exp (-Real.pi * z * (n:ℝ)^2) := by
  unfold phiR
  apply tsum_congr
  intro n
  have hn : 0 ≤ n^2 := sq_nonneg n
  have hcast : (n^2 : ℤ) = ((n^2).toNat : ℤ) := (Int.toNat_of_nonneg hn).symm
  rw [hcast, zpow_natCast]
  rw [← Real.exp_nat_mul]
  congr 1
  have hcast2 : (((n^2).toNat : ℕ) : ℝ) = (n:ℝ)^2 := by
    have hn' : (((n^2).toNat : ℕ) : ℤ) = n^2 := Int.toNat_of_nonneg hn
    have : (((n^2).toNat : ℕ) : ℝ) = ((n^2 : ℤ) : ℝ) := by exact_mod_cast hn'
    rw [this]
    push_cast
    ring
  rw [hcast2]
  ring

/-- Lemma 80: theta inversion. -/
lemma phiR_inversion {z : ℝ} (hz : 0 < z) :
    phiR (Real.exp (-Real.pi * z)) = z^(-1/2 : ℝ) * phiR (Real.exp (-Real.pi / z)) := by
  rw [phiR_exp_eq z]
  rw [show phiR (Real.exp (-Real.pi / z)) = ∑' n : ℤ, Real.exp (-Real.pi / z * (n:ℝ)^2) by
    rw [show -Real.pi / z = -Real.pi * (1/z) by ring]
    exact phiR_exp_eq (1/z)]
  rw [Real.tsum_exp_neg_mul_int_sq hz]
  have hzpow : z^(-1/2 : ℝ) = 1 / z^(1/2 : ℝ) := by
    rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hz.le]
    ring
  rw [hzpow]

/-- Lemma 77: the theta bridge. -/
lemma theta_bridge_real {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 - 2*(ch03Cubic (-(x:ℂ))).re = phiR x / phiR (x^9) := by
  have hx0c : (x:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx0
  have hxc : ‖(x:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    exact hx1
  have hx9 : 0 < x^9 := pow_pos hx0 9
  have hx91 : x^9 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
  have hphi9 : phi ((x:ℂ)^9) ≠ 0 := by
    rw [show (x:ℂ)^9 = ((x^9 : ℝ) : ℂ) by push_cast; ring, phi_ofReal]
    exact_mod_cast ne_of_gt (phiR_summable_pos hx9 hx91).2
  have hC := ch03Cubic_eq (-(x:ℂ)) (by simpa using hxc)
  have hdis := phi_three_dissection (x:ℂ) hx0c hxc
  have hratio := S_ratio (x:ℂ) hx0c hxc
  have hpow3 : (-(x:ℂ))^3 = -((x:ℂ)^3) := by ring
  have hcomplex : 1 - 2*ch03Cubic (-(x:ℂ)) = phi (x:ℂ) / phi ((x:ℂ)^9) := by
    rw [hC, hpow3, hdis]
    rw [show (phi ((x:ℂ)^9) + 2*(x:ℂ)*cubicS (x:ℂ)) / phi ((x:ℂ)^9) =
        1 + 2*(x:ℂ)*(cubicS (x:ℂ) / phi ((x:ℂ)^9)) by
      field_simp [hphi9]]
    rw [hratio]
    ring
  have hre := congrArg Complex.re hcomplex
  rw [show phi (x:ℂ) = (phiR x : ℂ) by rw [phi_ofReal],
      show phi ((x:ℂ)^9) = (phiR (x^9) : ℂ) by
        rw [show (x:ℂ)^9 = ((x^9 : ℝ) : ℂ) by push_cast; ring, phi_ofReal]] at hre
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_div] at hre
  norm_num at hre
  exact hre

/-- `H(t)` is a positive real number for `0 < t < 1`. -/
lemma H_eq_real_of_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    H (t:ℂ) = ((qPochR t (t^2) / (qPochR (t^3) (t^6))^3 : ℝ) : ℂ) := by
  have ht2 : |t^2| < 1 := by
    rw [abs_of_pos (pow_pos ht0 2)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht3 : |t^3| < 1 := by
    rw [abs_of_pos (pow_pos ht0 3)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht6 : |t^6| < 1 := by
    rw [abs_of_pos (pow_pos ht0 6)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  unfold H
  rw [show (↑t : ℂ) ^ 2 = ↑(t^2) by push_cast; ring,
      show (↑t : ℂ) ^ 3 = ↑(t^3) by push_cast; ring,
      show (↑t : ℂ) ^ 6 = ↑(t^6) by push_cast; ring]
  have hc1 : RNotes.qPochhammerInfinity (↑t : ℂ) (↑(t^2) : ℂ) = ((qPochR t (t^2) : ℝ) : ℂ) := by
    have := qPochR_cast t (t^2) (by simpa [abs_of_pos ht0] using ht1)
    simpa [RNotes.PartI.Chapter03.poch] using this.symm
  have hc2 : RNotes.qPochhammerInfinity (↑(t^3) : ℂ) (↑(t^6) : ℂ) = ((qPochR (t^3) (t^6) : ℝ) : ℂ) := by
    have := qPochR_cast (t^3) (t^6) ht6
    simpa [RNotes.PartI.Chapter03.poch] using this.symm
  rw [hc1, hc2]
  push_cast
  ring

/-- `H(-t)` is a positive real number for `0 < t < 1`. -/
lemma H_neg_eq_real_of_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    H (-(t:ℂ)) = ((qPochR (-t) (t^2) / (qPochR (-(t^3)) (t^6))^3 : ℝ) : ℂ) := by
  have ht2 : |t^2| < 1 := by
    rw [abs_of_pos (pow_pos ht0 2)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht3 : |-(t^3)| < 1 := by
    rw [abs_neg, abs_of_pos (pow_pos ht0 3)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht6 : |t^6| < 1 := by
    rw [abs_of_pos (pow_pos ht0 6)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  unfold H
  rw [show (-(↑t : ℂ)) ^ 2 = ↑(t^2) by push_cast; ring,
      show (-(↑t : ℂ)) ^ 3 = -↑(t^3) by push_cast; ring,
      show (-(↑t : ℂ)) ^ 6 = ↑(t^6) by push_cast; ring]
  have hc1 : RNotes.qPochhammerInfinity (-(↑t : ℂ)) (↑(t^2) : ℂ) = ((qPochR (-t) (t^2) : ℝ) : ℂ) := by
    have := qPochR_cast (-t) (t^2) (by simpa [abs_neg, abs_of_pos ht0] using ht1)
    simpa [RNotes.PartI.Chapter03.poch] using this.symm
  have hc2 : RNotes.qPochhammerInfinity (-↑(t^3) : ℂ) (↑(t^6) : ℂ) = ((qPochR (-(t^3)) (t^6) : ℝ) : ℂ) := by
    have := qPochR_cast (-(t^3)) (t^6) ht6
    simpa [RNotes.PartI.Chapter03.poch] using this.symm
  rw [hc1, hc2]
  push_cast
  ring

/-- Lemma 82a: `H(t) > 0` for `0 < t < 1`. -/
lemma H_pos_of_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < (H (t:ℂ)).re := by
  rw [H_eq_real_of_pos ht0 ht1]
  simp only [Complex.ofReal_re]
  have ht2 : |t^2| < 1 := by
    rw [abs_of_pos (pow_pos ht0 2)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht3 : |t^3| < 1 := by
    rw [abs_of_pos (pow_pos ht0 3)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht6 : |t^6| < 1 := by
    rw [abs_of_pos (pow_pos ht0 6)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have h1 : 0 < qPochR t (t^2) := qPochR_pos t (t^2) (by simpa [abs_of_pos ht0] using ht1) ht2
  have h2 : 0 < qPochR (t^3) (t^6) := qPochR_pos (t^3) (t^6) ht3 ht6
  positivity

/-- Lemma 82b: `H(-t) > 0` for `0 < t < 1`. -/
lemma H_neg_pos_of_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < (H (-(t:ℂ))).re := by
  rw [H_neg_eq_real_of_pos ht0 ht1]
  simp only [Complex.ofReal_re]
  have ht2 : |t^2| < 1 := by
    rw [abs_of_pos (pow_pos ht0 2)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht3 : |-(t^3)| < 1 := by
    rw [abs_neg, abs_of_pos (pow_pos ht0 3)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht6 : |t^6| < 1 := by
    rw [abs_of_pos (pow_pos ht0 6)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have h1 : 0 < qPochR (-t) (t^2) := qPochR_pos (-t) (t^2) (by simpa [abs_neg, abs_of_pos ht0] using ht1) ht2
  have h2 : 0 < qPochR (-(t^3)) (t^6) := qPochR_pos (-(t^3)) (t^6) ht3 ht6
  positivity

/-- Lemma 81: signed real cube root of `exp(-c)`. -/
lemma signed_root_exp {c : ℝ} (hc : 0 < c) :
    ch03SignedRoot (Real.exp (-c)) = Real.exp (-c/3) ∧
    ch03SignedRoot (-Real.exp (-c)) = -Real.exp (-c/3) := by
  have hpos : 0 < Real.exp (-c) := Real.exp_pos (-c)
  have hneg : -Real.exp (-c) < 0 := by linarith
  constructor
  · unfold ch03SignedRoot
    rw [if_neg (not_lt.mpr hpos.le)]
    change Real.exp (-c) ^ (1/3 : ℝ) = Real.exp (-c/3)
    rw [Real.rpow_def_of_pos hpos, Real.log_exp]
    congr 1
    ring
  · unfold ch03SignedRoot
    rw [if_pos hneg]
    congr 1
    simp only [neg_neg]
    change Real.exp (-c) ^ (1/3 : ℝ) = Real.exp (-c/3)
    rw [Real.rpow_def_of_pos hpos, Real.log_exp]
    congr 1
    ring

/-- Signed real cube root of a positive number. -/
lemma signed_root_pos {t : ℝ} (ht0 : 0 < t) :
    ch03SignedRoot t = Real.rpow t (1/3) := by
  unfold ch03SignedRoot
  rw [if_neg (not_lt.mpr ht0.le)]

/-- Signed real cube root of a negative number. -/
lemma signed_root_neg {t : ℝ} (ht0 : 0 < t) :
    ch03SignedRoot (-t) = -Real.rpow t (1/3) := by
  unfold ch03SignedRoot
  rw [if_pos (by linarith)]
  simp

/-- Lemma 82: real signs of the cubic continued fraction. -/
lemma cubic_product_real_signs {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < ch03CubicReal t ∧ ch03CubicReal (-t) < 0 := by
  set r : ℝ := Real.rpow t (1/3) with hrdef
  have hr0 : 0 < r := by
    rw [hrdef]
    exact Real.rpow_pos_of_pos ht0 _
  have hr1 : r < 1 := by
    rw [hrdef]
    have h := Real.rpow_lt_rpow ht0.le ht1 (by norm_num : (0:ℝ) < 1/3)
    simpa using h
  have hcube : r^3 = t := by
    rw [hrdef]
    have h := Real.rpow_inv_natCast_pow (x := t) (n := 3) ht0.le (by norm_num)
    simpa [one_div] using h
  have hroot : ch03SignedRoot t = r := by
    rw [hrdef, signed_root_pos ht0]
  have hrootneg : ch03SignedRoot (-t) = -r := by
    rw [hrdef, signed_root_neg ht0]
  have hrnorm : ‖(r:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hrnorm_neg : ‖((-r:ℝ):ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr0]
    exact hr1
  have hC : ch03Cubic (r:ℂ) = (r:ℂ) * H (t:ℂ) := by
    rw [ch03Cubic_eq (r:ℂ) hrnorm]
    have h3 : ((r:ℂ)^3) = (t:ℂ) := by
      rw [← Complex.ofReal_pow]
      exact congrArg (fun x : ℝ => (x:ℂ)) hcube
    exact congrArg (fun x => (r:ℂ) * H x) h3
  have hCneg : ch03Cubic ((-r:ℝ):ℂ) = ((-r:ℝ):ℂ) * H (-(t:ℂ)) := by
    rw [ch03Cubic_eq ((-r:ℝ):ℂ) hrnorm_neg]
    have h3 : (((-r:ℝ):ℂ)^3) = -(t:ℂ) := by
      rw [← Complex.ofReal_pow]
      have hrt : (-r)^3 = -t := by
        rw [show (-r)^3 = -(r^3) by ring, hcube]
      rw [hrt]
      push_cast
      ring
    rw [h3]
  have hGt : ch03CubicReal t = r * (H (t:ℂ)).re := by
    unfold ch03CubicReal
    rw [hroot, hC]
    simp
  have hGneg : ch03CubicReal (-t) = -r * (H (-(t:ℂ))).re := by
    unfold ch03CubicReal
    rw [hrootneg, hCneg]
    simp
  have hHt : 0 < (H (t:ℂ)).re := H_pos_of_pos ht0 ht1
  have hHneg : 0 < (H (-(t:ℂ))).re := H_neg_pos_of_pos ht0 ht1
  constructor
  · rw [hGt]
    exact mul_pos hr0 hHt
  · rw [hGneg]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hr0) hHneg

/-- Lemma 83: `φ(e^{-π/3}) / φ(e^{-3π}) = √3`. -/
lemma theta_ratio_at_one :
    phiR (Real.exp (-Real.pi/3)) / phiR (Real.exp (-3*Real.pi)) = Real.sqrt 3 := by
  have h := phiR_inversion (z := 1/3) (by norm_num)
  have e1 : -Real.pi * (1/3) = -Real.pi/3 := by ring
  have e2 : -Real.pi / (1/3) = -3*Real.pi := by ring
  rw [e1, e2] at h
  have hpos : 0 < phiR (Real.exp (-3*Real.pi)) :=
    (phiR_summable_pos (x := Real.exp (-3*Real.pi)) (by positivity) (by
      rw [Real.exp_lt_one_iff]
      linarith [Real.pi_pos])).2
  have hden : phiR (Real.exp (-3*Real.pi)) ≠ 0 := ne_of_gt hpos
  rw [h]
  rw [mul_div_cancel_right₀ _ hden]
  have h3 : (1/3 : ℝ) = 3^(-1 : ℝ) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3) 1]
    norm_num
  rw [h3, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
  rw [← Real.sqrt_eq_rpow]

/-- Lemma 84: `G(-e^{-π}) = (1-√3)/2`. -/
lemma cubic_negative_exp_pi :
    ch03CubicReal (-(Real.exp (-Real.pi))) = (1 - Real.sqrt 3)/2 := by
  have hroot := (signed_root_exp (c := Real.pi) Real.pi_pos).2
  have hx0 : 0 < Real.exp (-Real.pi/3) := Real.exp_pos _
  have hx1 : Real.exp (-Real.pi/3) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hbridge := theta_bridge_real hx0 hx1
  have hpow : (Real.exp (-Real.pi/3))^9 = Real.exp (-3*Real.pi) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpow, theta_ratio_at_one] at hbridge
  unfold ch03CubicReal
  rw [hroot]
  have hcast : ((-Real.exp (-Real.pi/3) : ℝ) : ℂ) = -(Real.exp (-Real.pi/3) : ℂ) := by
    push_cast
    ring
  rw [hcast]
  linarith

/-- Lemma 85 (general form): the quadratic relation for `G(±t)`. -/
lemma cubic_sign_relation_real {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2*(ch03CubicReal (-t))^2*(ch03CubicReal t)^2 + ch03CubicReal t + ch03CubicReal (-t) = 0 := by
  set r : ℝ := Real.rpow t (1/3) with hrdef
  have hr0 : 0 < r := by
    rw [hrdef]
    exact Real.rpow_pos_of_pos ht0 _
  have hr1 : r < 1 := by
    rw [hrdef]
    have h := Real.rpow_lt_rpow ht0.le ht1 (by norm_num : (0:ℝ) < 1/3)
    simpa using h
  have hcube : r^3 = t := by
    rw [hrdef]
    have h := Real.rpow_inv_natCast_pow (x := t) (n := 3) ht0.le (by norm_num)
    simpa [one_div] using h
  have hroot : ch03SignedRoot t = r := by
    rw [hrdef, signed_root_pos ht0]
  have hrootneg : ch03SignedRoot (-t) = -r := by
    rw [hrdef, signed_root_neg ht0]
  have hrnorm : ‖(r:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have h71 := cubic_sign_relation (r:ℂ) hrnorm
  have hHt := H_eq_real_of_pos ht0 ht1
  have hHneg := H_neg_eq_real_of_pos ht0 ht1
  have hC : ch03Cubic (r:ℂ) = (r:ℂ) * H (t:ℂ) := by
    rw [ch03Cubic_eq (r:ℂ) hrnorm]
    have h3 : ((r:ℂ)^3) = (t:ℂ) := by
      rw [← Complex.ofReal_pow]
      exact congrArg (fun x : ℝ => (x:ℂ)) hcube
    exact congrArg (fun x => (r:ℂ) * H x) h3
  have hCneg : ch03Cubic (-(r:ℂ)) = (-(r:ℂ)) * H (-(t:ℂ)) := by
    have hrnorm' : ‖(-(r:ℂ))‖ < 1 := by simpa using hrnorm
    rw [ch03Cubic_eq (-(r:ℂ)) hrnorm']
    have h3 : ((-(r:ℂ))^3) = -(t:ℂ) := by
      have hrt : (-r)^3 = -t := by
        rw [show (-r)^3 = -(r^3) by ring, hcube]
      have hcast : ((-r : ℝ) : ℂ) = -(r:ℂ) := by push_cast; ring
      have hcast2 : ((-t : ℝ) : ℂ) = -(t:ℂ) := by push_cast; ring
      rw [← hcast, ← Complex.ofReal_pow, ← hcast2]
      exact congrArg (fun x : ℝ => (x:ℂ)) hrt
    exact congrArg (fun x => (-(r:ℂ)) * H x) h3
  have himr : (ch03Cubic (r:ℂ)).im = 0 := by
    rw [hC, hHt]
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, mul_zero, add_zero]
  have himnr : (ch03Cubic (-(r:ℂ))).im = 0 := by
    rw [hCneg, hHneg]
    have hcast : ((-r : ℝ) : ℂ) = -(r:ℂ) := by push_cast; ring
    rw [← hcast]
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, mul_zero, add_zero]
  set v : ℝ := (ch03Cubic (r:ℂ)).re with hvdef
  set u : ℝ := (ch03Cubic (-(r:ℂ))).re with hudef
  have hcv : ch03Cubic (r:ℂ) = (v:ℂ) := by
    apply Complex.ext
    · simp [hvdef]
    · exact himr
  have hcu : ch03Cubic (-(r:ℂ)) = (u:ℂ) := by
    apply Complex.ext
    · simp [hudef]
    · exact himnr
  have h71' : (v:ℂ) + (u:ℂ) + 2*(v:ℂ)^2*(u:ℂ)^2 = 0 := by
    rw [← hcv, ← hcu]
    exact h71
  have hre : v + u + 2*(v^2*u^2) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    convert h71' using 1
    ring
  have hGr : ch03CubicReal t = v := by
    unfold ch03CubicReal
    rw [hroot]
  have hGnr : ch03CubicReal (-t) = u := by
    unfold ch03CubicReal
    rw [hrootneg]
    have hcast : ((-r : ℝ) : ℂ) = -(r:ℂ) := by push_cast; ring
    rw [hcast]
  rw [hGr, hGnr]
  linear_combination hre

/-- Lemma 85: the quadratic relation for `G(±e^{-π})`. -/
lemma cubic_exp_pi_quadratic :
    2*(ch03CubicReal (-(Real.exp (-Real.pi))))^2*(ch03CubicReal (Real.exp (-Real.pi)))^2
      + ch03CubicReal (Real.exp (-Real.pi)) + ch03CubicReal (-(Real.exp (-Real.pi))) = 0 ∧
    0 < ch03CubicReal (Real.exp (-Real.pi)) := by
  have ht0 : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  have ht1 : Real.exp (-Real.pi) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  exact ⟨cubic_sign_relation_real ht0 ht1, (cubic_product_real_signs ht0 ht1).1⟩

/-- Lemma 86: the unique positive root of the quadratic. -/
lemma cubic_exp_pi_unique_positive_root :
    0 < ((1 + Real.sqrt 3) * (-(1 + Real.sqrt 3) + Real.sqrt (6 * Real.sqrt 3))/4) ∧
    2*((1 - Real.sqrt 3)/2)^2 * (((1 + Real.sqrt 3) * (-(1 + Real.sqrt 3) + Real.sqrt (6 * Real.sqrt 3))/4))^2
      + ((1 + Real.sqrt 3) * (-(1 + Real.sqrt 3) + Real.sqrt (6 * Real.sqrt 3))/4) + (1 - Real.sqrt 3)/2 = 0 ∧
    ∀ v : ℝ, 0 < v → 2*((1 - Real.sqrt 3)/2)^2*v^2 + v + (1 - Real.sqrt 3)/2 = 0 →
      v = ((1 + Real.sqrt 3) * (-(1 + Real.sqrt 3) + Real.sqrt (6 * Real.sqrt 3))/4) := by
  set s : ℝ := Real.sqrt 3 with hsdef
  set t : ℝ := Real.sqrt (6 * Real.sqrt 3) with htdef
  set u : ℝ := (1 - Real.sqrt 3)/2 with hudef
  set v0 : ℝ := (1 + Real.sqrt 3) * (-(1 + Real.sqrt 3) + Real.sqrt (6 * Real.sqrt 3))/4 with hv0def
  have hs2 : s^2 = 3 := by rw [hsdef]; exact Real.sq_sqrt (by norm_num)
  have ht2 : t^2 = 6*s := by rw [htdef, hsdef]; exact Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr (by norm_num)
  have hs1 : 1 < s := by
    rw [hsdef, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht0 : 0 < t := by rw [htdef]; exact Real.sqrt_pos.mpr (by positivity)
  have hgt : 1 + s < t := by
    rw [htdef, Real.lt_sqrt (by positivity)]
    nlinarith [hs2]
  have hv0pos : 0 < v0 := by
    rw [hv0def]
    apply div_pos
    · apply mul_pos
      · rw [← hsdef]; linarith
      · rw [← hsdef, ← htdef]; linarith
    · norm_num
  have heq : 2*u^2*v0^2 + v0 + u = 0 := by
    rw [hudef, hv0def]
    rw [← hsdef, ← htdef]
    field_simp
    ring_nf
    linear_combination (s^4 + 2*s^3 + 2*s^2 + 2*s - 3 + (s^2+1)*t^2 - 2*(s^3+s^2+s+1)*t) * hs2 + 4 * ht2
  refine ⟨hv0pos, heq, ?_⟩
  intro v hvpos hveq
  have hfac : (v - v0) * (2*u^2*(v + v0) + 1) = 0 := by
    have hsub : 2*u^2*(v^2 - v0^2) + (v - v0) = 0 := by linarith
    convert hsub using 1
    ring
  have hnonzero : 2*u^2*(v + v0) + 1 ≠ 0 := by
    have hu2pos : 0 < 2*u^2 := by
      rw [hudef]
      have hne : (1 - Real.sqrt 3)/2 ≠ 0 := by
        have : 1 - Real.sqrt 3 ≠ 0 := by linarith [hs1]
        exact div_ne_zero this (by norm_num)
      positivity
    have hvsum : 0 < v + v0 := by linarith
    nlinarith
  have : v - v0 = 0 := (eq_zero_or_eq_zero_of_mul_eq_zero hfac).resolve_right hnonzero
  linarith

/-- Lemma 87: `G(e^{-π}) = v₀`. -/
lemma cubic_exp_pi_value :
    ch03CubicReal (Real.exp (-Real.pi)) =
      (1 + Real.sqrt 3) * (-(1 + Real.sqrt 3) + Real.sqrt (6 * Real.sqrt 3))/4 := by
  have hquad := cubic_exp_pi_quadratic
  have hu := cubic_negative_exp_pi
  have hroot := cubic_exp_pi_unique_positive_root.2.2
  apply hroot _ hquad.2
  rw [hu] at hquad
  exact hquad.1

/-- Lemma 88: `G(e^{-2π}) = (-(1+√3)+√(6√3))/4`. -/
lemma cubic_exp_two_pi_value :
    ch03CubicReal (Real.exp (-2*Real.pi)) =
      (-(1 + Real.sqrt 3) + Real.sqrt (6 * Real.sqrt 3))/4 := by
  set t : ℝ := Real.exp (-Real.pi) with htdef
  have ht0 : 0 < t := by rw [htdef]; positivity
  have ht1 : t < 1 := by
    rw [htdef, Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  set r : ℝ := Real.exp (-Real.pi/3) with hrdef
  have hr0 : 0 < r := by rw [hrdef]; positivity
  have hr1 : r < 1 := by
    rw [hrdef, Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hcube : r^3 = t := by
    rw [hrdef, htdef]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hrnorm : ‖(r:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hroot : ch03SignedRoot t = r := by
    rw [htdef, hrdef]
    exact (signed_root_exp (c := Real.pi) Real.pi_pos).1
  have hrootneg : ch03SignedRoot (-t) = -r := by
    rw [htdef, hrdef]
    exact (signed_root_exp (c := Real.pi) Real.pi_pos).2
  have hroot2 : ch03SignedRoot (t^2) = r^2 := by
    rw [htdef, hrdef]
    have h2 : (Real.exp (-Real.pi))^2 = Real.exp (-2*Real.pi) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h2]
    have h2' := (signed_root_exp (c := 2*Real.pi) (by positivity)).1
    rw [show -(2*Real.pi) = -2*Real.pi by ring] at h2'
    rw [h2']
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hr2norm : ‖((r:ℂ)^2)‖ < 1 := by
    rw [Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact pow_lt_one₀ hr0.le hr1 (by norm_num)
  have hprod := cubic_product_relation (r:ℂ) hrnorm
  have hHt := H_eq_real_of_pos ht0 ht1
  have hHneg := H_neg_eq_real_of_pos ht0 ht1
  have ht20 : 0 < t^2 := pow_pos ht0 2
  have ht21 : t^2 < 1 := pow_lt_one₀ ht0.le ht1 (by norm_num)
  have hHt2 := H_eq_real_of_pos ht20 ht21
  have hC : ch03Cubic (r:ℂ) = (r:ℂ) * H (t:ℂ) := by
    rw [ch03Cubic_eq (r:ℂ) hrnorm]
    have h3 : ((r:ℂ)^3) = (t:ℂ) := by
      rw [← Complex.ofReal_pow]
      exact congrArg (fun x : ℝ => (x:ℂ)) hcube
    exact congrArg (fun x => (r:ℂ) * H x) h3
  have hCneg : ch03Cubic (-(r:ℂ)) = (-(r:ℂ)) * H (-(t:ℂ)) := by
    have hrnorm' : ‖(-(r:ℂ))‖ < 1 := by simpa using hrnorm
    rw [ch03Cubic_eq (-(r:ℂ)) hrnorm']
    have h3 : ((-(r:ℂ))^3) = -(t:ℂ) := by
      have hrt : (-r)^3 = -t := by
        rw [show (-r)^3 = -(r^3) by ring, hcube]
      have hcast : ((-r : ℝ) : ℂ) = -(r:ℂ) := by push_cast; ring
      have hcast2 : ((-t : ℝ) : ℂ) = -(t:ℂ) := by push_cast; ring
      rw [← hcast, ← Complex.ofReal_pow, ← hcast2]
      exact congrArg (fun x : ℝ => (x:ℂ)) hrt
    exact congrArg (fun x => (-(r:ℂ)) * H x) h3
  have hC2 : ch03Cubic ((r:ℂ)^2) = ((r:ℂ)^2) * H ((t:ℂ)^2) := by
    rw [ch03Cubic_eq ((r:ℂ)^2) hr2norm]
    have h3 : (((r:ℂ)^2)^3) = ((t:ℂ)^2) := by
      have hrt : (r^2)^3 = t^2 := by
        rw [show (r^2)^3 = (r^3)^2 by ring, hcube]
      exact_mod_cast hrt
    exact congrArg (fun x => ((r:ℂ)^2) * H x) h3
  have himr : (ch03Cubic (r:ℂ)).im = 0 := by
    rw [hC, hHt]
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, mul_zero, add_zero]
  have himnr : (ch03Cubic (-(r:ℂ))).im = 0 := by
    rw [hCneg, hHneg]
    have hcast : ((-r : ℝ) : ℂ) = -(r:ℂ) := by push_cast; ring
    rw [← hcast]
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, mul_zero, add_zero]
  have himr2 : (ch03Cubic ((r:ℂ)^2)).im = 0 := by
    rw [hC2]
    rw [show (↑t:ℂ)^2 = ↑(t^2) by push_cast; ring]
    rw [hHt2]
    rw [show (↑r:ℂ)^2 = ↑(r^2) by push_cast; ring]
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, mul_zero, add_zero]
  set v : ℝ := (ch03Cubic (r:ℂ)).re with hvdef
  set u : ℝ := (ch03Cubic (-(r:ℂ))).re with hudef
  set w : ℝ := (ch03Cubic ((r:ℂ)^2)).re with hwdef
  have hcv : ch03Cubic (r:ℂ) = (v:ℂ) := by
    apply Complex.ext
    · simp [hvdef]
    · exact himr
  have hcu : ch03Cubic (-(r:ℂ)) = (u:ℂ) := by
    apply Complex.ext
    · simp [hudef]
    · exact himnr
  have hcw : ch03Cubic ((r:ℂ)^2) = (w:ℂ) := by
    apply Complex.ext
    · simp [hwdef]
    · exact himr2
  have hre : -v * u = w := by
    have h := congrArg Complex.re hprod
    rw [hcv, hcu, hcw] at h
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero] at h
    exact h
  have hGt : ch03CubicReal t = v := by
    unfold ch03CubicReal
    rw [hroot]
  have hGnr : ch03CubicReal (-t) = u := by
    unfold ch03CubicReal
    rw [hrootneg]
    have hcast : ((-r : ℝ) : ℂ) = -(r:ℂ) := by push_cast; ring
    rw [hcast]
  have hGt2 : ch03CubicReal (t^2) = w := by
    unfold ch03CubicReal
    rw [hroot2]
    have hcast : ((r^2 : ℝ) : ℂ) = (r:ℂ)^2 := by push_cast; ring
    rw [hcast]
  have hGprod : ch03CubicReal (t^2) = -ch03CubicReal t * ch03CubicReal (-t) := by
    rw [hGt2, hGt, hGnr]
    exact hre.symm
  have hvval : v = (1 + Real.sqrt 3) * (-(1 + Real.sqrt 3) + Real.sqrt (6 * Real.sqrt 3))/4 := by
    rw [← hGt]
    exact cubic_exp_pi_value
  have huvval : u = (1 - Real.sqrt 3)/2 := by
    rw [← hGnr]
    exact cubic_negative_exp_pi
  have ht2val : t^2 = Real.exp (-2*Real.pi) := by
    rw [htdef]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [ht2val] at hGprod
  rw [hGt, hGnr] at hGprod
  rw [hvval, huvval] at hGprod
  rw [hGprod]
  have hs2 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  set tt : ℝ := Real.sqrt (6 * Real.sqrt 3) with httdef
  have htt2 : tt^2 = 6 * Real.sqrt 3 := by rw [httdef]; exact Real.sq_sqrt (by positivity)
  field_simp
  ring_nf
  rw [hs2]
  have h3 : (Real.sqrt 3)^3 = 3 * Real.sqrt 3 := by nlinarith [hs2]
  rw [h3]
  ring

end
end RamanujanLostNotebook.PartI


