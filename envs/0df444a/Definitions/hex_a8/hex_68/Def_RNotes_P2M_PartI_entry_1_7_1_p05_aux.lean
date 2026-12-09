-- Prove2me | Definitions.hex_a8.hex_68.Def_RNotes_P2M_PartI_entry_1_7_1_p05_aux
-- name    : RNotes_P2M_PartI_entry_1_7_1_p05_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T06:29:29.216132+00:00
-- url     : https://prove2.me/theorems/a86804dc-dbd4-596f-9f74-7629023dfea2
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_7_1_p05_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_7_1_p05_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 38 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_7_1_p05_aux of the rnote repository at ea7f0168.

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_fe.hex_a2.Def_RNotes_P2M_PartI_entry_1_7_1_p01
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_56.hex_e3.Def_RNotes_PartII_Chapter03_Entry_3_4_4
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Helper lemmas for Entry 1.7.1 (iii)-(v)

Route: `.goedel/route-1_7_1_p345.md`, full lemma list `.goedel/gpt/a-1_7_1-345.md`.
Lemmas 1-21 and 23-30; the node files `entry_1_7_1_p05.lean`, `entry_1_7_1_p03.lean`,
`entry_1_7_1_p04.lean` prove Lemmas 22, 25, 31.
-/
namespace RamanujanLostNotebook.PartI

/-! ## Lemma 2: the platform `psi` is a Ramanujan theta -/

theorem p71_psi_eq (z : ℂ) :
    thetaPsi z = RNotes.ramanujanTheta z (z ^ 3) := by
  calc
    thetaPsi z = RNotes.PartII.Chapter01.Entry_1_6_6.psi z := by
      unfold thetaPsi RNotes.PartII.Chapter01.Entry_1_6_6.psi
        RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm
      apply tsum_congr
      intro n
      congr 1
    _ = RNotes.ramanujanTheta (z ^ 3) z :=
      RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_theta z
    _ = RNotes.ramanujanTheta z (z ^ 3) :=
      RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap _ _

/-- Lemma 3 (i): `psi(q^2) = F(q^2,q^6)`. -/
theorem p71_psi_sq (q : ℂ) :
    thetaPsi (q ^ 2) = RNotes.ramanujanTheta (q ^ 2) (q ^ 6) := by
  rw [p71_psi_eq]
  congr 1
  ring

/-- Lemma 3 (ii): `q * psi(q^10) = q * F(q^10,q^30)`. -/
theorem p71_psi_ten (q : ℂ) :
    q * thetaPsi (q ^ 10) = q * RNotes.ramanujanTheta (q ^ 10) (q ^ 30) := by
  rw [p71_psi_eq]
  congr 1
  ring

/-- Lemma 4 (i): `thetaPsi 0 = 1`. -/
theorem p71_thetaPsi_zero : thetaPsi 0 = 1 := by
  unfold thetaPsi
  rw [tsum_eq_sum (s := ({0} : Finset ℕ))]
  · simp
  · intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hpos : 0 < n * (n + 1) / 2 :=
      Nat.div_pos (by nlinarith) (by norm_num)
    exact zero_pow (Nat.ne_of_gt hpos)

/-- Lemma 4 (ii): `qPochInf 0 0 = 1`. -/
theorem p71_qPochInf_zero : qPochInf 0 0 = 1 := by
  simp [qPochInf]

/-- Lemma 4 (iii): `eulerF 0 = 1`. -/
theorem p71_eulerF_zero : eulerF 0 = 1 := by
  unfold eulerF
  exact p71_qPochInf_zero

/-- Lemma 4 (iv): `F(0,0) = 1`. -/
theorem p71_theta_zero_zero : RNotes.ramanujanTheta 0 0 = 1 := by
  rw [RNotes.ramanujanTheta_right_zero]
  ring

/-- Lemma 4 (v): `P(0,0) = 1`. -/
theorem p71_qPochhammerInfinity_zero_zero : RNotes.qPochhammerInfinity 0 0 = 1 := by
  simp [RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

/-! ## Lemma 5: uniform product nonvanishing -/

theorem p71_qPoch_ne (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i b : ℕ)
    (hi : 0 < i) (hb : 0 < b) :
    RNotes.qPochhammerInfinity (q ^ i) (q ^ b) ≠ 0 :=
  RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ i) (q ^ b)
    (p71_normPow q hq i hi) (p71_normPow q hq b hb)

theorem p71_qPoch_neg_ne (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i b : ℕ)
    (hi : 0 < i) (hb : 0 < b) :
    RNotes.qPochhammerInfinity (-(q ^ i)) (q ^ b) ≠ 0 :=
  RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-(q ^ i)) (q ^ b)
    (by rw [norm_neg]; exact p71_normPow q hq i hi) (p71_normPow q hq b hb)

/-! ## Lemma 6: a fourth root remains in the disk -/

theorem p71_fourth_root (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ∃ x : ℂ, x ^ 4 = q ∧ x ≠ 0 ∧ ‖x‖ < 1 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 4)
  refine ⟨x, hx, ?_, ?_⟩
  · intro hz
    apply hq0
    rw [← hx, hz]
    norm_num
  · have h4 : ‖x‖ ^ 4 < 1 := by
      rw [← norm_pow, hx]
      exact hq
    by_contra h
    push Not at h
    have h1 : 1 ≤ ‖x‖ ^ 4 := one_le_pow₀ h
    linarith

/-! ## Lemma 8: the difference sign selector -/

theorem p71_one_sub_eps_even (k : ℤ) (h : 2 ∣ k) :
    1 - (-1 : ℂ) ^ k.natAbs = 0 := by
  have hEven : Even k.natAbs := by
    rw [Int.natAbs_even, even_iff_two_dvd]
    exact h
  rw [hEven.neg_one_pow]
  norm_num

theorem p71_one_sub_eps_odd (k : ℤ) (h : ¬ 2 ∣ k) :
    1 - (-1 : ℂ) ^ k.natAbs = 2 := by
  have hOdd : ¬ Even k.natAbs := by
    intro he
    exact h (even_iff_two_dvd.mp (Int.natAbs_even.mp he))
  have hneg : (-1 : ℂ) ^ k.natAbs = -1 := by
    rw [neg_one_pow_eq_ite]
    simp [hOdd]
  rw [hneg]
  norm_num

/-! ## Lemma 9A: the odd-index equivalence -/

/-- The map `k ↦ 2k+1` is a bijection from `ℤ` onto the odd integers. -/
def p71_oddEquiv : ℤ ≃ {n : ℤ // Odd n} where
  toFun k := ⟨2 * k + 1, by exact ⟨k, by ring⟩⟩
  invFun n := (n.1 - 1) / 2
  left_inv k := by
    show (2 * k + 1 - 1) / 2 = k
    rw [show 2 * k + 1 - 1 = 2 * k by ring, Int.mul_ediv_cancel_left k (by norm_num)]
  right_inv n := by
    obtain ⟨m, hm⟩ := n
    obtain ⟨k, hk⟩ := hm
    apply Subtype.ext
    show 2 * ((m - 1) / 2) + 1 = m
    rw [hk]
    rw [show 2 * k + 1 - 1 = 2 * k by ring, Int.mul_ediv_cancel_left k (by norm_num)]

/-! ## Lemma 9B: pairing a `ℤ`-sum with the symmetry `g(-k-1)=g(k)` -/

theorem p71_tsum_pair {g : ℤ → ℂ} (hsum : Summable g)
    (hpair : ∀ k : ℤ, g (-k-1) = g k) :
    ∑' k : ℤ, g k = 2 * ∑' m : ℕ, g m := by
  have h1 : Summable (fun m : ℕ => g m) :=
    hsum.comp_injective Int.ofNat_injective
  have h2 : Summable (fun m : ℕ => g (-(m+1))) :=
    hsum.comp_injective (fun a b hab => Int.negSucc.inj hab)
  rw [tsum_of_nat_of_neg_add_one h1 h2]
  have h3 : (∑' m : ℕ, g (-(m+1))) = ∑' m : ℕ, g m := by
    apply tsum_congr
    intro m
    simpa [sub_eq_add_neg, add_comm] using hpair (m : ℤ)
  rw [h3]
  ring

/-! ## Lemma 10: `F(z,1) = 2 psi(z)` -/

theorem p71_psi_eq_entry (z : ℂ) :
    thetaPsi z = RNotes.PartII.Chapter01.Entry_1_6_6.psi z := by
  rw [p71_psi_eq, RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_theta,
    RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap]

theorem p71_theta_base_one (z : ℂ) (hz : ‖z‖ < 1) :
    RNotes.ramanujanTheta z 1 = 2 * thetaPsi z := by
  rw [p71_psi_eq_entry]
  exact RNotes.PartII.Chapter03.Entry_3_4_4.ramanujanTheta_base_one_eq_two_mul_psi344 z hz

/-! ## Lemma 11: odd part of `phi` -/

/-- The natural-exponent identity `(2k+1)^2 = 1 + 8 * F(k)`. -/
theorem p71_odd_sq_exp (k : ℤ) :
    (2 * k + 1).natAbs ^ 2 = 1 + 8 * RNotes.thetaForwardExponent k := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [RNotes.thetaForwardExponent_cast]
  have hsq : |2 * k + 1| ^ 2 = (2 * k + 1) ^ 2 := by rw [sq_abs]
  rw [hsq]
  nlinarith [RNotes.two_mul_thetaForwardInteger k]

/-- The forward exponent is invariant under `k ↦ -k-1`. -/
theorem p71_Fexp_neg_one (k : ℤ) :
    RNotes.thetaForwardExponent (-k-1) = RNotes.thetaForwardExponent k := by
  apply Nat.cast_injective (R := ℤ)
  rw [RNotes.thetaForwardExponent_cast, RNotes.thetaForwardExponent_cast]
  simp only [RNotes.thetaForwardInteger]
  congr 1
  ring

theorem p71_phi_odd (x : ℂ) (hx : ‖x‖ < 1) :
    thetaPhi x - thetaPhi (-x) = 4 * x * thetaPsi (x ^ 8) := by
  have s1 : RNotes.ThetaSummable x x := by
    simpa using p71_thetaSummable_pos x hx 1 1 (by norm_num) (by norm_num)
  have s2 : RNotes.ThetaSummable (-x) (-x) := by
    simpa using p71_thetaSummable_neg x hx 1 1 (by norm_num) (by norm_num)
  have hterm1 : ∀ n : ℤ, RNotes.ramanujanThetaTerm x x n = x ^ (n.natAbs ^ 2) := by
    intro n
    rw [RNotes.ramanujanThetaTerm, ← pow_add, p71_F_add_B]
  have hterm2 : ∀ n : ℤ, RNotes.ramanujanThetaTerm (-x) (-x) n =
      (-1 : ℂ) ^ n.natAbs * x ^ (n.natAbs ^ 2) := by
    intro n
    rw [p71_term_neg, hterm1]
  have hsum1 : Summable (fun n : ℤ => x ^ (n.natAbs ^ 2)) := s1.congr hterm1
  have hsum2 : Summable (fun n : ℤ => (-1 : ℂ) ^ n.natAbs * x ^ (n.natAbs ^ 2)) :=
    s2.congr hterm2
  have hphi1 : thetaPhi x = ∑' n : ℤ, x ^ (n.natAbs ^ 2) := by
    rw [p71_thetaPhi_eq, RNotes.ramanujanTheta]
    exact tsum_congr hterm1
  have hphi2 : thetaPhi (-x) =
      ∑' n : ℤ, (-1 : ℂ) ^ n.natAbs * x ^ (n.natAbs ^ 2) := by
    rw [p71_thetaPhi_eq, RNotes.ramanujanTheta]
    exact tsum_congr hterm2
  have hsub : thetaPhi x - thetaPhi (-x) =
      ∑' n : ℤ, (1 - (-1 : ℂ) ^ n.natAbs) * x ^ (n.natAbs ^ 2) := by
    rw [hphi1, hphi2, ← hsum1.tsum_sub hsum2]
    apply tsum_congr
    intro n
    ring
  have hsel : ∀ n : ℤ, (1 - (-1 : ℂ) ^ n.natAbs) * x ^ (n.natAbs ^ 2) =
      2 * (if Odd n then x ^ (n.natAbs ^ 2) else 0) := by
    intro n
    rcases Int.even_or_odd n with hn | hn
    · have hnot : ¬ Odd n := Int.not_odd_iff_even.mpr hn
      rw [p71_one_sub_eps_even n (even_iff_two_dvd.mp hn), zero_mul, if_neg hnot]
      ring
    · have hnot : ¬ 2 ∣ n := fun h2 => (Int.not_even_iff_odd.2 hn) (even_iff_two_dvd.mpr h2)
      rw [p71_one_sub_eps_odd n hnot, if_pos hn]
  have hsum3 : Summable (fun n : ℤ => 2 * (if Odd n then x ^ (n.natAbs ^ 2) else 0)) := by
    refine Summable.of_norm_bounded (hsum1.norm.mul_left 2) ?_
    intro n
    rcases Int.even_or_odd n with hn | hn
    · rw [if_neg (Int.not_odd_iff_even.mpr hn), mul_zero, norm_zero]
      positivity
    · rw [if_pos hn, norm_mul]
      norm_num
  have hsum4 : (∑' n : ℤ, (1 - (-1 : ℂ) ^ n.natAbs) * x ^ (n.natAbs ^ 2))
      = 2 * ∑' n : ℤ, (if Odd n then x ^ (n.natAbs ^ 2) else 0) := by
    rw [show (fun n : ℤ => (1 - (-1 : ℂ) ^ n.natAbs) * x ^ (n.natAbs ^ 2))
        = (fun n : ℤ => 2 * (if Odd n then x ^ (n.natAbs ^ 2) else 0)) from funext hsel,
      tsum_mul_left]
  have hodd : (∑' n : ℤ, (if Odd n then x ^ (n.natAbs ^ 2) else 0))
      = ∑' k : ℤ, x ^ ((2 * k + 1).natAbs ^ 2) := by
    have hsupp : Function.support (fun n : ℤ => if Odd n then x ^ (n.natAbs ^ 2) else 0)
        ⊆ {n : ℤ | Odd n} := by
      intro n hn
      rw [Function.mem_support] at hn
      rw [Set.mem_setOf_eq]
      by_contra h
      exact hn (by rw [if_neg h])
    have h1 : (∑' n : ℤ, (if Odd n then x ^ (n.natAbs ^ 2) else 0))
        = ∑' n : {n : ℤ // Odd n}, (if Odd n.1 then x ^ (n.1.natAbs ^ 2) else 0) :=
      (tsum_subtype_eq_of_support_subset hsupp).symm
    have h1' : (∑' n : {n : ℤ // Odd n}, (if Odd n.1 then x ^ (n.1.natAbs ^ 2) else 0))
        = ∑' n : {n : ℤ // Odd n}, x ^ (n.1.natAbs ^ 2) := by
      apply tsum_congr
      intro n
      rw [if_pos n.2]
    have h2 : (∑' n : {n : ℤ // Odd n}, x ^ (n.1.natAbs ^ 2))
        = ∑' k : ℤ, x ^ ((2 * k + 1).natAbs ^ 2) :=
      (p71_oddEquiv.tsum_eq (fun n : {n : ℤ // Odd n} => x ^ (n.1.natAbs ^ 2))).symm
    rw [h1, h1', h2]
  have hsumg : Summable (fun k : ℤ => x ^ ((2 * k + 1).natAbs ^ 2)) := by
    have hs : RNotes.ThetaSummable (x ^ 8) 1 :=
      RNotes.thetaSummable_of_norm_mul_lt_one (x ^ 8) 1
        (by simpa using p71_normPow x hx 8 (by norm_num))
    refine (hs.mul_left x).congr ?_
    intro k
    rw [RNotes.ramanujanThetaTerm, one_pow, mul_one]
    congr 1
    rw [p71_odd_sq_exp]
    push_cast
    rw [pow_add, pow_one, pow_mul]
  have hpairg : ∀ k : ℤ, x ^ ((2 * (-k-1) + 1).natAbs ^ 2) =
      x ^ ((2 * k + 1).natAbs ^ 2) := by
    intro k
    congr 1
    rw [show 2 * (-k - 1) + 1 = -(2 * k + 1) by ring, Int.natAbs_neg]
  have hpair := p71_tsum_pair hsumg hpairg
  have hnat : (∑' m : ℕ, x ^ ((2 * (m : ℤ) + 1).natAbs ^ 2)) = x * thetaPsi (x ^ 8) := by
    have h1 : (∑' m : ℕ, x ^ ((2 * (m : ℤ) + 1).natAbs ^ 2))
        = ∑' m : ℕ, x * (x ^ 8) ^ (RNotes.thetaForwardExponent (m : ℤ)) := by
      apply tsum_congr
      intro m
      rw [p71_odd_sq_exp (m : ℤ)]
      push_cast
      rw [pow_add, pow_one, pow_mul]
    rw [h1, tsum_mul_left]
    congr 1
  rw [hsub, hsum4, hodd, hpair, hnat]
  ring

/-! ## Lemma 12: odd part of `F(x,x^9)` -/

/-- The exponent identities for the odd part of `F(x,x^9)`. -/
theorem p71_theta_odd_exp_pos (m : ℕ) :
    RNotes.thetaForwardExponent (2*m+1) + 9 * RNotes.thetaBackwardExponent (2*m+1) =
      20*m^2+12*m+1 := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
  apply mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0)
  have h1 := RNotes.two_mul_thetaForwardInteger (2*(m:ℤ)+1)
  have h2 := RNotes.two_mul_thetaBackwardInteger (2*(m:ℤ)+1)
  nlinarith

theorem p71_theta_odd_exp_neg (m : ℕ) :
    RNotes.thetaForwardExponent (-(2*(m:ℤ)+1)) +
        9 * RNotes.thetaBackwardExponent (-(2*(m:ℤ)+1)) = 20*m^2+28*m+9 := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
  apply mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0)
  have h1 := RNotes.two_mul_thetaForwardInteger (-(2*(m:ℤ)+1))
  have h2 := RNotes.two_mul_thetaBackwardInteger (-(2*(m:ℤ)+1))
  nlinarith

theorem p71_theta_prod_exp_pos (m : ℕ) :
    1 + 32 * RNotes.thetaForwardExponent m + 8 * RNotes.thetaBackwardExponent m =
      20*m^2+12*m+1 := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
  apply mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0)
  have h1 := RNotes.two_mul_thetaForwardInteger (m:ℤ)
  have h2 := RNotes.two_mul_thetaBackwardInteger (m:ℤ)
  nlinarith

theorem p71_theta_prod_exp_neg (m : ℕ) :
    1 + 32 * RNotes.thetaForwardExponent (-(m+1)) +
        8 * RNotes.thetaBackwardExponent (-(m+1)) = 20*m^2+28*m+9 := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
  apply mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0)
  have h1 := RNotes.two_mul_thetaForwardInteger (-((m:ℤ)+1))
  have h2 := RNotes.two_mul_thetaBackwardInteger (-((m:ℤ)+1))
  nlinarith

/-- The exponent identity `F(2k+1) + 9 B(2k+1) = 1 + 32 F(k) + 8 B(k)`. -/
theorem p71_theta_odd_exp (k : ℤ) :
    RNotes.thetaForwardExponent (2*k+1) + 9 * RNotes.thetaBackwardExponent (2*k+1) =
      1 + 32 * RNotes.thetaForwardExponent k + 8 * RNotes.thetaBackwardExponent k := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast,
    RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
  apply mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0)
  have h1 := RNotes.two_mul_thetaForwardInteger (2*k+1)
  have h2 := RNotes.two_mul_thetaBackwardInteger (2*k+1)
  have h3 := RNotes.two_mul_thetaForwardInteger k
  have h4 := RNotes.two_mul_thetaBackwardInteger k
  nlinarith

/-- The odd-index term identity, for the summability of the reindexed function. -/
theorem p71_theta_prod_term_odd (x : ℂ) (k : ℤ) :
    x * (x^32)^(RNotes.thetaForwardExponent k) * (x^8)^(RNotes.thetaBackwardExponent k)
      = x^(RNotes.thetaForwardExponent (2*k+1) + 9 * RNotes.thetaBackwardExponent (2*k+1)) := by
  rw [p71_theta_odd_exp k]
  calc
    x * (x^32)^(RNotes.thetaForwardExponent k) * (x^8)^(RNotes.thetaBackwardExponent k)
        = x^1 * x^(32 * RNotes.thetaForwardExponent k) *
            x^(8 * RNotes.thetaBackwardExponent k) := by
          rw [pow_one, ← pow_mul, ← pow_mul]
    _ = x^(1 + 32 * RNotes.thetaForwardExponent k +
            8 * RNotes.thetaBackwardExponent k) := by
          rw [← pow_add, ← pow_add]

/-- The term identities for the product-side split of `F(x^32,x^8)`. -/
theorem p71_theta_prod_term_pos (x : ℂ) (m : ℕ) :
    x * (x^32)^(RNotes.thetaForwardExponent m) * (x^8)^(RNotes.thetaBackwardExponent m)
      = x^(20*m^2+12*m+1) := by
  calc
    x * (x^32)^(RNotes.thetaForwardExponent m) * (x^8)^(RNotes.thetaBackwardExponent m)
        = x^1 * x^(32 * RNotes.thetaForwardExponent m) *
            x^(8 * RNotes.thetaBackwardExponent m) := by
          rw [pow_one, ← pow_mul, ← pow_mul]
    _ = x^(1 + 32 * RNotes.thetaForwardExponent m +
            8 * RNotes.thetaBackwardExponent m) := by
          rw [← pow_add, ← pow_add]
    _ = x^(20*m^2+12*m+1) := by rw [p71_theta_prod_exp_pos m]

theorem p71_theta_prod_term_neg (x : ℂ) (m : ℕ) :
    x * (x^32)^(RNotes.thetaForwardExponent (-((m:ℤ)+1))) *
        (x^8)^(RNotes.thetaBackwardExponent (-((m:ℤ)+1))) = x^(20*m^2+28*m+9) := by
  calc
    x * (x^32)^(RNotes.thetaForwardExponent (-((m:ℤ)+1))) *
        (x^8)^(RNotes.thetaBackwardExponent (-((m:ℤ)+1)))
        = x^1 * x^(32 * RNotes.thetaForwardExponent (-((m:ℤ)+1))) *
            x^(8 * RNotes.thetaBackwardExponent (-((m:ℤ)+1))) := by
          rw [pow_one, ← pow_mul, ← pow_mul]
    _ = x^(1 + 32 * RNotes.thetaForwardExponent (-((m:ℤ)+1)) +
            8 * RNotes.thetaBackwardExponent (-((m:ℤ)+1))) := by
          rw [← pow_add, ← pow_add]
    _ = x^(20*m^2+28*m+9) := by rw [p71_theta_prod_exp_neg m]

theorem p71_theta_odd (x : ℂ) (hx : ‖x‖ < 1) :
    RNotes.ramanujanTheta x (x^9) - RNotes.ramanujanTheta (-x) (-(x^9)) =
      2 * x * RNotes.ramanujanTheta (x^8) (x^32) := by
  have s1 : RNotes.ThetaSummable x (x^9) := by
    simpa using p71_thetaSummable_pos x hx 1 9 (by norm_num) (by norm_num)
  have s2 : RNotes.ThetaSummable (-x) (-(x^9)) := by
    simpa using p71_thetaSummable_neg x hx 1 9 (by norm_num) (by norm_num)
  have hterm1 : ∀ n : ℤ, RNotes.ramanujanThetaTerm x (x^9) n =
      x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n) := by
    intro n
    rw [RNotes.ramanujanThetaTerm, ← pow_mul, ← pow_add]
  have hterm2 : ∀ n : ℤ, RNotes.ramanujanThetaTerm (-x) (-(x^9)) n =
      (-1 : ℂ) ^ n.natAbs *
        x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n) := by
    intro n
    rw [p71_term_neg, hterm1]
  have hsum1 : Summable (fun n : ℤ =>
      x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n)) :=
    s1.congr hterm1
  have hsum2 : Summable (fun n : ℤ =>
      (-1 : ℂ) ^ n.natAbs *
        x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n)) :=
    s2.congr hterm2
  have htheta1 : RNotes.ramanujanTheta x (x^9) =
      ∑' n : ℤ, x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n) := by
    rw [RNotes.ramanujanTheta]
    exact tsum_congr hterm1
  have htheta2 : RNotes.ramanujanTheta (-x) (-(x^9)) =
      ∑' n : ℤ, (-1 : ℂ) ^ n.natAbs *
        x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n) := by
    rw [RNotes.ramanujanTheta]
    exact tsum_congr hterm2
  have hsub : RNotes.ramanujanTheta x (x^9) - RNotes.ramanujanTheta (-x) (-(x^9)) =
      ∑' n : ℤ, (1 - (-1 : ℂ) ^ n.natAbs) *
        x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n) := by
    rw [htheta1, htheta2, ← hsum1.tsum_sub hsum2]
    apply tsum_congr
    intro n
    ring
  have hsel : ∀ n : ℤ, (1 - (-1 : ℂ) ^ n.natAbs) *
        x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n) =
      2 * (if Odd n then
        x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n) else 0) := by
    intro n
    rcases Int.even_or_odd n with hn | hn
    · have hnot : ¬ Odd n := Int.not_odd_iff_even.mpr hn
      rw [p71_one_sub_eps_even n (even_iff_two_dvd.mp hn), zero_mul, if_neg hnot]
      ring
    · have hnot : ¬ 2 ∣ n := fun h2 => (Int.not_even_iff_odd.2 hn) (even_iff_two_dvd.mpr h2)
      rw [p71_one_sub_eps_odd n hnot, if_pos hn]
  have hsum3 : Summable (fun n : ℤ => 2 * (if Odd n then
      x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n) else 0)) := by
    refine Summable.of_norm_bounded (hsum1.norm.mul_left 2) ?_
    intro n
    rcases Int.even_or_odd n with hn | hn
    · rw [if_neg (Int.not_odd_iff_even.mpr hn), mul_zero, norm_zero]
      positivity
    · rw [if_pos hn, norm_mul]
      norm_num
  have hsum4 : (∑' n : ℤ, (1 - (-1 : ℂ) ^ n.natAbs) *
        x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n))
      = 2 * ∑' n : ℤ, (if Odd n then
        x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n) else 0) := by
    rw [show (fun n : ℤ => (1 - (-1 : ℂ) ^ n.natAbs) *
          x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n))
        = (fun n : ℤ => 2 * (if Odd n then
          x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n) else 0))
        from funext hsel, tsum_mul_left]
  have hodd : (∑' n : ℤ, (if Odd n then
        x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n) else 0))
      = ∑' k : ℤ, x ^ (RNotes.thetaForwardExponent (2*k+1) +
          9 * RNotes.thetaBackwardExponent (2*k+1)) := by
    have hsupp : Function.support (fun n : ℤ => if Odd n then
        x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n) else 0)
        ⊆ {n : ℤ | Odd n} := by
      intro n hn
      rw [Function.mem_support] at hn
      rw [Set.mem_setOf_eq]
      by_contra h
      exact hn (by rw [if_neg h])
    have h1 : (∑' n : ℤ, (if Odd n then
          x ^ (RNotes.thetaForwardExponent n + 9 * RNotes.thetaBackwardExponent n) else 0))
        = ∑' n : {n : ℤ // Odd n}, (if Odd n.1 then
          x ^ (RNotes.thetaForwardExponent n.1 + 9 * RNotes.thetaBackwardExponent n.1) else 0) :=
      (tsum_subtype_eq_of_support_subset hsupp).symm
    have h1' : (∑' n : {n : ℤ // Odd n}, (if Odd n.1 then
          x ^ (RNotes.thetaForwardExponent n.1 + 9 * RNotes.thetaBackwardExponent n.1) else 0))
        = ∑' n : {n : ℤ // Odd n},
          x ^ (RNotes.thetaForwardExponent n.1 + 9 * RNotes.thetaBackwardExponent n.1) := by
      apply tsum_congr
      intro n
      rw [if_pos n.2]
    have h2 : (∑' n : {n : ℤ // Odd n},
          x ^ (RNotes.thetaForwardExponent n.1 + 9 * RNotes.thetaBackwardExponent n.1))
        = ∑' k : ℤ, x ^ (RNotes.thetaForwardExponent (2*k+1) +
            9 * RNotes.thetaBackwardExponent (2*k+1)) :=
      (p71_oddEquiv.tsum_eq (fun n : {n : ℤ // Odd n} =>
        x ^ (RNotes.thetaForwardExponent n.1 + 9 * RNotes.thetaBackwardExponent n.1))).symm
    rw [h1, h1', h2]
  -- Summability of the reindexed function, via the product form.
  have hsumg : Summable (fun k : ℤ => x ^ (RNotes.thetaForwardExponent (2*k+1) +
      9 * RNotes.thetaBackwardExponent (2*k+1))) := by
    have hs : RNotes.ThetaSummable (x^32) (x^8) :=
      RNotes.thetaSummable_of_norm_mul_lt_one (x^32) (x^8)
        (by rw [← pow_add, norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num))
    refine (hs.mul_left x).congr ?_
    intro k
    rw [RNotes.ramanujanThetaTerm]
    rw [← p71_theta_prod_term_odd x k]
    ring
  -- Split the bilateral sum into nonnegative and negative indices.
  have hsplit : (∑' k : ℤ, x ^ (RNotes.thetaForwardExponent (2*k+1) +
        9 * RNotes.thetaBackwardExponent (2*k+1)))
      = (∑' m : ℕ, x ^ (20*m^2+12*m+1)) +
        (∑' m : ℕ, x ^ (20*m^2+28*m+9)) := by
    have hgn : Summable (fun m : ℕ => x ^ (RNotes.thetaForwardExponent (2*(m:ℤ)+1) +
        9 * RNotes.thetaBackwardExponent (2*(m:ℤ)+1))) :=
      hsumg.comp_injective Int.ofNat_injective
    have hgm : Summable (fun m : ℕ => x ^ (RNotes.thetaForwardExponent (2*(-((m:ℤ)+1))+1) +
        9 * RNotes.thetaBackwardExponent (2*(-((m:ℤ)+1))+1))) :=
      hsumg.comp_injective (fun a b hab => Int.negSucc.inj hab)
    have hpos : (∑' m : ℕ, x ^ (RNotes.thetaForwardExponent (2*(m:ℤ)+1) +
          9 * RNotes.thetaBackwardExponent (2*(m:ℤ)+1)))
        = ∑' m : ℕ, x ^ (20*m^2+12*m+1) :=
      tsum_congr (fun m => congrArg (fun n : ℕ => x ^ n) (p71_theta_odd_exp_pos m))
    have hneg : (∑' m : ℕ, x ^ (RNotes.thetaForwardExponent (2*(-((m:ℤ)+1))+1) +
          9 * RNotes.thetaBackwardExponent (2*(-((m:ℤ)+1))+1)))
        = ∑' m : ℕ, x ^ (20*m^2+28*m+9) :=
      tsum_congr (fun m => by
        rw [show 2 * (-((m:ℤ)+1)) + 1 = -(2*(m:ℤ)+1) by ring]
        exact congrArg (fun n : ℕ => x ^ n) (p71_theta_odd_exp_neg m))
    calc
      (∑' k : ℤ, x ^ (RNotes.thetaForwardExponent (2*k+1) +
          9 * RNotes.thetaBackwardExponent (2*k+1)))
          = (∑' m : ℕ, x ^ (RNotes.thetaForwardExponent (2*(m:ℤ)+1) +
              9 * RNotes.thetaBackwardExponent (2*(m:ℤ)+1)))
            + (∑' m : ℕ, x ^ (RNotes.thetaForwardExponent (2*(-((m:ℤ)+1))+1) +
              9 * RNotes.thetaBackwardExponent (2*(-((m:ℤ)+1))+1))) :=
            tsum_of_nat_of_neg_add_one hgn hgm
      _ = (∑' m : ℕ, x ^ (20*m^2+12*m+1)) +
            (∑' m : ℕ, x ^ (20*m^2+28*m+9)) := by rw [hpos, hneg]
  -- The product side, split the same way.
  have hR : x * RNotes.ramanujanTheta (x^32) (x^8)
      = (∑' m : ℕ, x ^ (20*m^2+12*m+1)) +
        (∑' m : ℕ, x ^ (20*m^2+28*m+9)) := by
    have hs : RNotes.ThetaSummable (x^32) (x^8) :=
      RNotes.thetaSummable_of_norm_mul_lt_one (x^32) (x^8)
        (by rw [← pow_add, norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num))
    have hsumf : Summable (fun n : ℤ => x * RNotes.ramanujanThetaTerm (x^32) (x^8) n) :=
      hs.mul_left x
    have hsplitR : (∑' n : ℤ, x * RNotes.ramanujanThetaTerm (x^32) (x^8) n)
        = (∑' m : ℕ, x * RNotes.ramanujanThetaTerm (x^32) (x^8) (m:ℤ))
          + ∑' m : ℕ, x * RNotes.ramanujanThetaTerm (x^32) (x^8) (-((m:ℤ)+1)) :=
      tsum_of_nat_of_neg_add_one
        (hsumf.comp_injective Int.ofNat_injective)
        (hsumf.comp_injective (fun a b hab => Int.negSucc.inj hab))
    have hpos : (∑' m : ℕ, x * RNotes.ramanujanThetaTerm (x^32) (x^8) (m:ℤ))
        = ∑' m : ℕ, x ^ (20*m^2+12*m+1) :=
      tsum_congr (fun m => by
        rw [RNotes.ramanujanThetaTerm, ← mul_assoc]
        exact p71_theta_prod_term_pos x m)
    have hneg : (∑' m : ℕ, x * RNotes.ramanujanThetaTerm (x^32) (x^8) (-((m:ℤ)+1)))
        = ∑' m : ℕ, x ^ (20*m^2+28*m+9) :=
      tsum_congr (fun m => by
        rw [RNotes.ramanujanThetaTerm, ← mul_assoc]
        exact p71_theta_prod_term_neg x m)
    rw [RNotes.ramanujanTheta, ← tsum_mul_left]
    calc
      (∑' n : ℤ, x * RNotes.ramanujanThetaTerm (x^32) (x^8) n)
          = (∑' m : ℕ, x * RNotes.ramanujanThetaTerm (x^32) (x^8) (m:ℤ))
            + ∑' m : ℕ, x * RNotes.ramanujanThetaTerm (x^32) (x^8) (-((m:ℤ)+1)) :=
            hsplitR
      _ = (∑' m : ℕ, x ^ (20*m^2+12*m+1)) +
            (∑' m : ℕ, x ^ (20*m^2+28*m+9)) := by rw [hpos, hneg]
  rw [hsub, hsum4, hodd, hsplit, ← hR]
  rw [RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap (x^32) (x^8)]
  ring

/-! ## Lemma 13: subtract the two part-(i) factorizations -/

/-- The part-(i) factorization in rnote's product and theta notation. -/
theorem p71_factorization_rn (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    RNotes.ramanujanTheta q q + RNotes.ramanujanTheta (q ^ 5) (q ^ 5) =
      2 * RNotes.ramanujanTheta q (q ^ 9) *
        RNotes.qPochhammerInfinity (q ^ 8) (q ^ 20) *
        RNotes.qPochhammerInfinity (q ^ 12) (q ^ 20) /
          (RNotes.qPochhammerInfinity (q ^ 4) (q ^ 20) *
            RNotes.qPochhammerInfinity (q ^ 16) (q ^ 20)) := by
  have h := p71_factorization q hq0 hq
  simp only [p71_thetaPhi_eq, p71_ramanujanTheta_eq, p71_qPochInf_eq] at h
  simpa using h

theorem p71_plus_core_x (x : ℂ) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    (thetaPsi (x ^ 8) + x ^ 4 * thetaPsi (x ^ 40)) *
        (RNotes.qPochhammerInfinity (x ^ 4) (x ^ 20) *
          RNotes.qPochhammerInfinity (x ^ 16) (x ^ 20))
      = RNotes.ramanujanTheta (x ^ 8) (x ^ 32) *
        (RNotes.qPochhammerInfinity (x ^ 8) (x ^ 20) *
          RNotes.qPochhammerInfinity (x ^ 12) (x ^ 20)) := by
  have hx5 : ‖x ^ 5‖ < 1 := p71_normPow x hx 5 (by norm_num)
  have hfac1 := p71_factorization_rn x hx0 hx
  have hfac2 := p71_factorization_rn (-x) (neg_ne_zero.mpr hx0) (by rwa [norm_neg])
  have hfac2' : RNotes.ramanujanTheta (-x) (-x) +
      RNotes.ramanujanTheta (-(x ^ 5)) (-(x ^ 5)) =
      2 * RNotes.ramanujanTheta (-x) (-(x ^ 9)) *
        RNotes.qPochhammerInfinity (x ^ 8) (x ^ 20) *
        RNotes.qPochhammerInfinity (x ^ 12) (x ^ 20) /
          (RNotes.qPochhammerInfinity (x ^ 4) (x ^ 20) *
            RNotes.qPochhammerInfinity (x ^ 16) (x ^ 20)) := by
    have h := hfac2
    rw [show (-x) ^ 4 = x ^ 4 by ring, show (-x) ^ 5 = -(x ^ 5) by ring,
      show (-x) ^ 8 = x ^ 8 by ring, show (-x) ^ 9 = -(x ^ 9) by ring,
      show (-x) ^ 12 = x ^ 12 by ring, show (-x) ^ 16 = x ^ 16 by ring,
      show (-x) ^ 20 = x ^ 20 by ring] at h
    exact h
  have hsub : (RNotes.ramanujanTheta x x - RNotes.ramanujanTheta (-x) (-x)) +
      (RNotes.ramanujanTheta (x ^ 5) (x ^ 5) -
        RNotes.ramanujanTheta (-(x ^ 5)) (-(x ^ 5))) =
      2 * (RNotes.ramanujanTheta x (x ^ 9) -
        RNotes.ramanujanTheta (-x) (-(x ^ 9))) *
        RNotes.qPochhammerInfinity (x ^ 8) (x ^ 20) *
        RNotes.qPochhammerInfinity (x ^ 12) (x ^ 20) /
          (RNotes.qPochhammerInfinity (x ^ 4) (x ^ 20) *
            RNotes.qPochhammerInfinity (x ^ 16) (x ^ 20)) := by
    linear_combination hfac1 - hfac2'
  have hphi1 : RNotes.ramanujanTheta x x - RNotes.ramanujanTheta (-x) (-x) =
      4 * x * thetaPsi (x ^ 8) := by
    have h := p71_phi_odd x hx
    simp only [p71_thetaPhi_eq] at h
    exact h
  have hphi2 : RNotes.ramanujanTheta (x ^ 5) (x ^ 5) -
      RNotes.ramanujanTheta (-(x ^ 5)) (-(x ^ 5)) =
      4 * x ^ 5 * thetaPsi (x ^ 40) := by
    have h := p71_phi_odd (x ^ 5) hx5
    simp only [p71_thetaPhi_eq] at h
    rw [show (x ^ 5) ^ 8 = x ^ 40 by ring] at h
    exact h
  have hodd := p71_theta_odd x hx
  rw [hphi1, hphi2, hodd] at hsub
  have hmain : thetaPsi (x ^ 8) + x ^ 4 * thetaPsi (x ^ 40) =
      RNotes.ramanujanTheta (x ^ 8) (x ^ 32) *
        (RNotes.qPochhammerInfinity (x ^ 8) (x ^ 20) *
          RNotes.qPochhammerInfinity (x ^ 12) (x ^ 20)) /
          (RNotes.qPochhammerInfinity (x ^ 4) (x ^ 20) *
            RNotes.qPochhammerInfinity (x ^ 16) (x ^ 20)) := by
    have h := hsub
    rw [show 4 * x * thetaPsi (x ^ 8) + 4 * x ^ 5 * thetaPsi (x ^ 40) =
        4 * x * (thetaPsi (x ^ 8) + x ^ 4 * thetaPsi (x ^ 40)) by ring,
      show 2 * (2 * x * RNotes.ramanujanTheta (x ^ 8) (x ^ 32)) *
          RNotes.qPochhammerInfinity (x ^ 8) (x ^ 20) *
          RNotes.qPochhammerInfinity (x ^ 12) (x ^ 20) /
            (RNotes.qPochhammerInfinity (x ^ 4) (x ^ 20) *
              RNotes.qPochhammerInfinity (x ^ 16) (x ^ 20)) =
        4 * x * (RNotes.ramanujanTheta (x ^ 8) (x ^ 32) *
          (RNotes.qPochhammerInfinity (x ^ 8) (x ^ 20) *
            RNotes.qPochhammerInfinity (x ^ 12) (x ^ 20)) /
            (RNotes.qPochhammerInfinity (x ^ 4) (x ^ 20) *
              RNotes.qPochhammerInfinity (x ^ 16) (x ^ 20))) by ring] at h
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hx0) h
  have hP416 : RNotes.qPochhammerInfinity (x ^ 4) (x ^ 20) *
      RNotes.qPochhammerInfinity (x ^ 16) (x ^ 20) ≠ 0 :=
    mul_ne_zero (p71_qPoch_ne x hx0 hx 4 20 (by norm_num) (by norm_num))
      (p71_qPoch_ne x hx0 hx 16 20 (by norm_num) (by norm_num))
  rw [hmain, div_mul_cancel₀ _ hP416]

/-! ## Lemma 14: root-free plus core, cross-multiplied -/

theorem p71_plus_core_cross (q : ℂ) (hq : ‖q‖ < 1) :
    (thetaPsi (q ^ 2) + q * thetaPsi (q ^ 10)) *
      (RNotes.qPochhammerInfinity (q ^ 1) (q ^ 5) *
        RNotes.qPochhammerInfinity (q ^ 4) (q ^ 5))
    = RNotes.ramanujanTheta (q ^ 2) (q ^ 8) *
      (RNotes.qPochhammerInfinity (q ^ 2) (q ^ 5) *
        RNotes.qPochhammerInfinity (q ^ 3) (q ^ 5)) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [p71_thetaPsi_zero, p71_theta_zero_zero, p71_qPochhammerInfinity_zero_zero]
  · obtain ⟨x, hx4, hx0, hx⟩ := p71_fourth_root q hq0 hq
    have h := p71_plus_core_x x hx0 hx
    rw [← hx4]
    simpa [show (x ^ 4) ^ 2 = x ^ 8 by ring, show (x ^ 4) ^ 3 = x ^ 12 by ring,
      show (x ^ 4) ^ 4 = x ^ 16 by ring, show (x ^ 4) ^ 5 = x ^ 20 by ring,
      show (x ^ 4) ^ 8 = x ^ 32 by ring, show (x ^ 4) ^ 10 = x ^ 40 by ring] using h

/-! ## Lemma 16: Jacobi product for `F(q^2,q^8)` -/

theorem p71_jtp_2_8 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    RNotes.ramanujanTheta (q ^ 2) (q ^ 8) =
      RNotes.qPochhammerInfinity (-(q ^ 2)) (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ 8)) (q ^ 10) *
          RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) := by
  have h := p71_jtpPos q hq0 hq 2 8 (by norm_num)
  simpa [Nat.reduceAdd] using h

/-! ## Lemma 17: base-5 splits -/

theorem p71_split5 (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    RNotes.qPochhammerInfinity (q ^ j) (q ^ 5) =
      RNotes.qPochhammerInfinity (q ^ j) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ (j + 5)) (q ^ 10) := by
  rw [p71_splitPow q hq j 5 2 (by norm_num) (by norm_num)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_zero, add_zero,
    mul_one, Nat.reduceMul]

/-! ## Lemma 18: plus-side sign pairs -/

theorem p71_sign_plus (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    RNotes.qPochhammerInfinity (q ^ j) (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ j)) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ (2 * j)) (q ^ 20) := by
  have h10 : ‖q ^ 10‖ < 1 := p71_normPow q hq 10 (by norm_num)
  rw [RNotes.qPochhammerInfinity_mul_neg (q ^ j) (q ^ 10) h10]
  rw [show (q ^ j) ^ 2 = q ^ (2 * j) by ring, show (q ^ 10) ^ 2 = q ^ 20 by ring]

/-! ## Lemma 19: base-10 splits -/

theorem p71_split10 (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    RNotes.qPochhammerInfinity (q ^ j) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ j) (q ^ 20) *
        RNotes.qPochhammerInfinity (q ^ (j + 10)) (q ^ 20) := by
  rw [p71_splitPow q hq j 10 2 (by norm_num) (by norm_num)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_zero, add_zero,
    mul_one, Nat.reduceMul]

/-! ## Lemma 20: plus product ledger -/

theorem p71_product_plus (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    RNotes.ramanujanTheta (q ^ 2) (q ^ 8) *
      (RNotes.qPochhammerInfinity (q ^ 2) (q ^ 5) *
        RNotes.qPochhammerInfinity (q ^ 3) (q ^ 5)) *
      (RNotes.qPochhammerInfinity (q ^ 1) (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ 3)) (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ 7)) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 9) (q ^ 10))
    = RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) *
      (RNotes.qPochhammerInfinity (q ^ 1) (q ^ 5) *
        RNotes.qPochhammerInfinity (q ^ 4) (q ^ 5)) := by
  have hQ2 : RNotes.qPochhammerInfinity (q ^ 2) (q ^ 10) ≠ 0 :=
    p71_qPoch_ne q hq0 hq 2 10 (by norm_num) (by norm_num)
  have hQ3 : RNotes.qPochhammerInfinity (q ^ 3) (q ^ 10) ≠ 0 :=
    p71_qPoch_ne q hq0 hq 3 10 (by norm_num) (by norm_num)
  have hQ7 : RNotes.qPochhammerInfinity (q ^ 7) (q ^ 10) ≠ 0 :=
    p71_qPoch_ne q hq0 hq 7 10 (by norm_num) (by norm_num)
  have hQ8 : RNotes.qPochhammerInfinity (q ^ 8) (q ^ 10) ≠ 0 :=
    p71_qPoch_ne q hq0 hq 8 10 (by norm_num) (by norm_num)
  have hN2 : RNotes.qPochhammerInfinity (-(q ^ 2)) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ 4) (q ^ 20) /
        RNotes.qPochhammerInfinity (q ^ 2) (q ^ 10) := by
    rw [eq_div_iff hQ2, mul_comm]
    exact p71_sign_plus q hq 2
  have hN3 : RNotes.qPochhammerInfinity (-(q ^ 3)) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ 6) (q ^ 20) /
        RNotes.qPochhammerInfinity (q ^ 3) (q ^ 10) := by
    rw [eq_div_iff hQ3, mul_comm]
    exact p71_sign_plus q hq 3
  have hN7 : RNotes.qPochhammerInfinity (-(q ^ 7)) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ 14) (q ^ 20) /
        RNotes.qPochhammerInfinity (q ^ 7) (q ^ 10) := by
    rw [eq_div_iff hQ7, mul_comm]
    exact p71_sign_plus q hq 7
  have hN8 : RNotes.qPochhammerInfinity (-(q ^ 8)) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ 16) (q ^ 20) /
        RNotes.qPochhammerInfinity (q ^ 8) (q ^ 10) := by
    rw [eq_div_iff hQ8, mul_comm]
    exact p71_sign_plus q hq 8
  have hQ4 : RNotes.qPochhammerInfinity (q ^ 4) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ 4) (q ^ 20) *
        RNotes.qPochhammerInfinity (q ^ 14) (q ^ 20) := by
    simpa using p71_split10 q hq 4
  have hQ6 : RNotes.qPochhammerInfinity (q ^ 6) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ 6) (q ^ 20) *
        RNotes.qPochhammerInfinity (q ^ 16) (q ^ 20) := by
    simpa using p71_split10 q hq 6
  rw [p71_jtp_2_8 q hq0 hq]
  rw [p71_split5 q hq 2, p71_split5 q hq 3, p71_split5 q hq 1, p71_split5 q hq 4]
  rw [hN2, hN3, hN7, hN8, hQ4, hQ6]
  field_simp [hQ2, hQ3, hQ7, hQ8]

/-! ## Lemma 21: cross-multiplied form of (v) -/

theorem p71_cross_v (q : ℂ) (hq : ‖q‖ < 1) :
    (thetaPsi (q ^ 2) + q * thetaPsi (q ^ 10)) *
      (RNotes.qPochhammerInfinity (q ^ 1) (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ 3)) (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ 7)) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 9) (q ^ 10))
    = RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [p71_thetaPsi_zero]
  · have hD5 : RNotes.qPochhammerInfinity (q ^ 1) (q ^ 5) *
        RNotes.qPochhammerInfinity (q ^ 4) (q ^ 5) ≠ 0 :=
      mul_ne_zero (p71_qPoch_ne q hq0 hq 1 5 (by norm_num) (by norm_num))
        (p71_qPoch_ne q hq0 hq 4 5 (by norm_num) (by norm_num))
    have h20 := p71_product_plus q hq0 hq
    rw [← p71_plus_core_cross q hq] at h20
    apply mul_right_cancel₀ hD5
    calc
      ((thetaPsi (q ^ 2) + q * thetaPsi (q ^ 10)) *
          (RNotes.qPochhammerInfinity (q ^ 1) (q ^ 10) *
            RNotes.qPochhammerInfinity (-(q ^ 3)) (q ^ 10) *
            RNotes.qPochhammerInfinity (-(q ^ 7)) (q ^ 10) *
            RNotes.qPochhammerInfinity (q ^ 9) (q ^ 10))) *
          (RNotes.qPochhammerInfinity (q ^ 1) (q ^ 5) *
            RNotes.qPochhammerInfinity (q ^ 4) (q ^ 5))
          = (thetaPsi (q ^ 2) + q * thetaPsi (q ^ 10)) *
              (RNotes.qPochhammerInfinity (q ^ 1) (q ^ 5) *
                RNotes.qPochhammerInfinity (q ^ 4) (q ^ 5)) *
              (RNotes.qPochhammerInfinity (q ^ 1) (q ^ 10) *
                RNotes.qPochhammerInfinity (-(q ^ 3)) (q ^ 10) *
                RNotes.qPochhammerInfinity (-(q ^ 7)) (q ^ 10) *
                RNotes.qPochhammerInfinity (q ^ 9) (q ^ 10)) := by ring
      _ = RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) *
          (RNotes.qPochhammerInfinity (q ^ 1) (q ^ 5) *
            RNotes.qPochhammerInfinity (q ^ 4) (q ^ 5)) := h20

end RamanujanLostNotebook.PartI


