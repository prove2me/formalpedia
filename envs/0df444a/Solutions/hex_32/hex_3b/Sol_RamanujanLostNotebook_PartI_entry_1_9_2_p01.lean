-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_9_2_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:13:01.068485+00:00
-- url     : https://prove2.me/submissions/e2f4e244-d0e7-44d4-b60d-0fccc188f8bd

import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Mathlib
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_9_2_p01`

Title: U2, V2 dissection component 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.2, p. 42, eq. (1.9.17).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI


private def e192_tri (n : ℕ) : ℕ := n * (n + 1) / 2

private theorem e192_twice (n : ℕ) :
    2 * e192_tri n = n * (n + 1) := by
  unfold e192_tri
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

private theorem e192_choose (n : ℕ) :
    2 * Nat.choose n 2 + 2 * n = n * (n + 1) := by
  have ht := RNotes.forward_triangular_eq_choose_add n
  have he := e192_twice n
  dsimp only [e192_tri] at he
  omega

private theorem e192_exponents (n : ℕ) :
    15 * n + 25 * Nat.choose n 2 = e192_tri (5 * n) ∧
    10 * (n + 1) + 25 * Nat.choose (n + 1) 2 =
      e192_tri (5 * n + 4) ∧
    1 + 20 * n + 25 * Nat.choose n 2 =
      e192_tri (5 * n + 1) ∧
    1 + 5 * (n + 1) + 25 * Nat.choose (n + 1) 2 =
      e192_tri (5 * n + 3) ∧
    3 + 25 * e192_tri n = e192_tri (5 * n + 2) := by
  have hc := e192_choose n
  have hc1 := e192_choose (n + 1)
  have ht0 := e192_twice (5 * n)
  have ht4 := e192_twice (5 * n + 4)
  have ht1 := e192_twice (5 * n + 1)
  have ht3 := e192_twice (5 * n + 3)
  have ht2 := e192_twice (5 * n + 2)
  have htn := e192_twice n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hc, ht0]
  · nlinarith only [hc1, ht4]
  · nlinarith only [hc, ht1]
  · nlinarith only [hc1, ht3]
  · nlinarith only [htn, ht2]

private theorem e192_row0 (r : ℂ) (n : ℕ) :
    RNotes.ramanujanThetaTerm (r ^ 15) (r ^ 10) (n : ℤ) =
      r ^ e192_tri (5 * n) := by
  calc
    _ = (r ^ 15) ^ n * (r ^ 25) ^ (Nat.choose n 2) := by
      rw [RNotes.ramanujanThetaTerm_natCast]
      simp only [RNotes.thetaNatTerm]
      rw [show r ^ 15 * r ^ 10 = r ^ 25 by ring]
    _ = r ^ (15 * n + 25 * Nat.choose n 2) := by
      simp only [pow_mul, pow_add, pow_one]
    _ = _ := by rw [(e192_exponents n).1]

private theorem e192_row4 (r : ℂ) (n : ℕ) :
    RNotes.ramanujanThetaTerm (r ^ 15) (r ^ 10)
      (Int.negSucc n) = r ^ e192_tri (5 * n + 4) := by
  have hn : (Int.negSucc n) = -((n + 1 : ℕ) : ℤ) := by omega
  calc
    _ = (r ^ 10) ^ (n + 1) *
        (r ^ 25) ^ (Nat.choose (n + 1) 2) := by
      rw [hn, RNotes.ramanujanThetaTerm_neg_natCast]
      simp only [RNotes.thetaNatTerm]
      rw [show r ^ 15 * r ^ 10 = r ^ 25 by ring]
    _ = r ^ (10 * (n + 1) + 25 * Nat.choose (n + 1) 2) := by
      simp only [pow_mul, pow_add, pow_one]
    _ = _ := by rw [(e192_exponents n).2.1]

private theorem e192_row1 (r : ℂ) (n : ℕ) :
    r * RNotes.ramanujanThetaTerm (r ^ 20) (r ^ 5) (n : ℤ) =
      r ^ e192_tri (5 * n + 1) := by
  calc
    _ = r * ((r ^ 20) ^ n * (r ^ 25) ^ (Nat.choose n 2)) := by
      rw [RNotes.ramanujanThetaTerm_natCast]
      simp only [RNotes.thetaNatTerm]
      rw [show r ^ 20 * r ^ 5 = r ^ 25 by ring]
    _ = r ^ (1 + 20 * n + 25 * Nat.choose n 2) := by
      simp only [pow_mul, pow_add, pow_one]
      ring
    _ = _ := by rw [(e192_exponents n).2.2.1]

private theorem e192_row3 (r : ℂ) (n : ℕ) :
    r * RNotes.ramanujanThetaTerm (r ^ 20) (r ^ 5)
      (Int.negSucc n) = r ^ e192_tri (5 * n + 3) := by
  have hn : (Int.negSucc n) = -((n + 1 : ℕ) : ℤ) := by omega
  calc
    _ = r * ((r ^ 5) ^ (n + 1) *
        (r ^ 25) ^ (Nat.choose (n + 1) 2)) := by
      rw [hn, RNotes.ramanujanThetaTerm_neg_natCast]
      simp only [RNotes.thetaNatTerm]
      rw [show r ^ 20 * r ^ 5 = r ^ 25 by ring]
    _ = r ^ (1 + 5 * (n + 1) + 25 * Nat.choose (n + 1) 2) := by
      simp only [pow_mul, pow_add, pow_one]
      ring
    _ = _ := by rw [(e192_exponents n).2.2.2.1]

private theorem e192_row2 (r : ℂ) (n : ℕ) :
    r ^ 3 * (r ^ 25) ^ e192_tri n =
      r ^ e192_tri (5 * n + 2) := by
  calc
    _ = r ^ (3 + 25 * e192_tri n) := by
      rw [pow_add, pow_mul]
    _ = _ := by rw [(e192_exponents n).2.2.2.2]

private def e192_modFiveEquiv : (Fin 5 × ℕ) ≃ ℕ where
  toFun p := p.1.val + 5 * p.2
  invFun n := (⟨n % 5, Nat.mod_lt _ (by decide)⟩, n / 5)
  left_inv := by
    rintro ⟨i, n⟩
    have hi := i.isLt
    apply Prod.ext
    · apply Fin.ext
      change (i.val + 5 * n) % 5 = i.val
      omega
    · change (i.val + 5 * n) / 5 = n
      omega
  right_inv := by
    intro n
    change n % 5 + 5 * (n / 5) = n
    omega

private theorem e192_tsum_modFive (f : ℕ → ℂ) (hf : Summable f) :
    (∑' n : ℕ, f n) =
      ∑ i : Fin 5, ∑' j : ℕ, f (i.val + 5 * j) := by
  have hs : Summable (fun p : Fin 5 × ℕ =>
      f (p.1.val + 5 * p.2)) :=
    e192_modFiveEquiv.summable_iff.mpr hf
  calc
    _ = ∑' p : Fin 5 × ℕ, f (p.1.val + 5 * p.2) :=
      (e192_modFiveEquiv.tsum_eq f).symm
    _ = _ := by rw [hs.tsum_prod, tsum_fintype]

private theorem e192_thetaA (r : ℂ) (hr : ‖r‖ < 1) :
    RNotes.ramanujanTheta (r ^ 15) (r ^ 10) =
      (∑' n : ℕ, r ^ e192_tri (5 * n)) +
        (∑' n : ℕ, r ^ e192_tri (5 * n + 4)) := by
  have hprod : ‖r ^ 15 * r ^ 10‖ < 1 := by
    rw [show r ^ 15 * r ^ 10 = r ^ 25 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by decide)
  have ht : Summable
      (RNotes.ramanujanThetaTerm (r ^ 15) (r ^ 10)) :=
    RNotes.thetaSummable_of_norm_mul_lt_one _ _ hprod
  have hp : Summable (fun n : ℕ =>
      RNotes.ramanujanThetaTerm (r ^ 15) (r ^ 10) (n : ℤ)) :=
    ht.comp_injective (by intro a b h; exact_mod_cast h)
  have hn : Summable (fun n : ℕ =>
      RNotes.ramanujanThetaTerm (r ^ 15) (r ^ 10)
        (Int.negSucc n)) :=
    ht.comp_injective (by intro a b h; omega)
  unfold RNotes.ramanujanTheta
  have hterms :
      (fun k : ℤ => RNotes.ramanujanThetaTerm (r ^ 15) (r ^ 10) k) =
        Int.rec (motive := fun _ => ℂ)
          (fun n : ℕ => RNotes.ramanujanThetaTerm (r ^ 15) (r ^ 10) (n : ℤ))
          (fun n : ℕ => RNotes.ramanujanThetaTerm (r ^ 15) (r ^ 10) (Int.negSucc n)) := by
    funext k
    cases k with
    | ofNat n => rfl
    | negSucc n => rfl
  rw [hterms, tsum_int_rec hp hn]
  congr 1
  · exact tsum_congr (e192_row0 r)
  · exact tsum_congr (e192_row4 r)

private theorem e192_thetaB (r : ℂ) (hr : ‖r‖ < 1) :
    r * RNotes.ramanujanTheta (r ^ 20) (r ^ 5) =
      (∑' n : ℕ, r ^ e192_tri (5 * n + 1)) +
        (∑' n : ℕ, r ^ e192_tri (5 * n + 3)) := by
  have hprod : ‖r ^ 20 * r ^ 5‖ < 1 := by
    rw [show r ^ 20 * r ^ 5 = r ^ 25 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by decide)
  have ht : Summable
      (RNotes.ramanujanThetaTerm (r ^ 20) (r ^ 5)) :=
    RNotes.thetaSummable_of_norm_mul_lt_one _ _ hprod
  have hp : Summable (fun n : ℕ =>
      RNotes.ramanujanThetaTerm (r ^ 20) (r ^ 5) (n : ℤ)) :=
    ht.comp_injective (by intro a b h; exact_mod_cast h)
  have hn : Summable (fun n : ℕ =>
      RNotes.ramanujanThetaTerm (r ^ 20) (r ^ 5)
        (Int.negSucc n)) :=
    ht.comp_injective (by intro a b h; omega)
  unfold RNotes.ramanujanTheta
  have hterms :
      (fun k : ℤ => RNotes.ramanujanThetaTerm (r ^ 20) (r ^ 5) k) =
        Int.rec (motive := fun _ => ℂ)
          (fun n : ℕ => RNotes.ramanujanThetaTerm (r ^ 20) (r ^ 5) (n : ℤ))
          (fun n : ℕ => RNotes.ramanujanThetaTerm (r ^ 20) (r ^ 5) (Int.negSucc n)) := by
    funext k
    cases k with
    | ofNat n => rfl
    | negSucc n => rfl
  rw [hterms, tsum_int_rec hp hn, mul_add, ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  · exact tsum_congr (e192_row1 r)
  · exact tsum_congr (e192_row3 r)

private theorem e192_psi_summable (r : ℂ) (hr : ‖r‖ < 1) :
    Summable (fun n : ℕ => r ^ e192_tri n) := by
  have ht := RNotes.summable_thetaNatTerm r r hr
  apply ht.congr
  intro n
  unfold RNotes.thetaNatTerm e192_tri
  calc
    r ^ n * r ^ Nat.choose n 2 =
        r ^ (Nat.choose n 2 + n) := by
          rw [pow_add]
          ac_rfl
    _ = r ^ (n * (n + 1) / 2) := by
          rw [RNotes.forward_triangular_eq_choose_add]

private theorem e192_core (r : ℂ) (hr : ‖r‖ < 1) :
    thetaPsi r =
      r ^ 3 * thetaPsi (r ^ 25) +
        RNotes.ramanujanTheta (r ^ 15) (r ^ 10) +
          r * RNotes.ramanujanTheta (r ^ 20) (r ^ 5) := by
  let f : ℕ → ℂ := fun n => r ^ e192_tri n
  have hf : Summable f := e192_psi_summable r hr
  have hblocks :
      (∑' n : ℕ, f n) =
        (∑' n : ℕ, f (5 * n)) +
        (∑' n : ℕ, f (5 * n + 1)) +
        (∑' n : ℕ, f (5 * n + 2)) +
        (∑' n : ℕ, f (5 * n + 3)) +
        (∑' n : ℕ, f (5 * n + 4)) := by
    rw [e192_tsum_modFive f hf]
    norm_num [Fin.sum_univ_succ, Nat.add_comm] <;> ac_rfl
  have hA := e192_thetaA r hr
  have hB := e192_thetaB r hr
  have hC :
      r ^ 3 * thetaPsi (r ^ 25) =
        (∑' n : ℕ, f (5 * n + 2)) := by
    unfold thetaPsi
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    exact e192_row2 r n
  change (∑' n : ℕ, f n) = _
  rw [hblocks]
  dsimp only [f] at hA hB hC
  rw [hC, hA, hB]
  all_goals ring

private theorem e192_psi_platform (z : ℂ) :
    thetaPsi z =
      RNotes.PartII.Chapter01.Entry_1_6_6.psi z := by
  unfold thetaPsi RNotes.PartII.Chapter01.Entry_1_6_6.psi
    RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm
  apply tsum_congr
  intro n
  congr 1

private theorem e192_platform_theta (a b : ℂ) :
    ramanujanTheta a b = RNotes.ramanujanTheta a b := rfl

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((thetaPsi ((Complex.exp (((Real.log q : ℂ) / 5))))) / (((Complex.exp (((Real.log q : ℂ) / 5))) ^ 3) * (thetaPsi (((q : ℂ) ^ 5))))) = ((1 + ((ramanujanTheta (((q : ℂ) ^ 2)) (((q : ℂ) ^ 3))) / (((Complex.exp (((Real.log q : ℂ) / 5))) ^ 3) * (thetaPsi (((q : ℂ) ^ 5)))))) + ((ramanujanTheta ((q : ℂ)) (((q : ℂ) ^ 4))) / (((Complex.exp (((Real.log q : ℂ) / 5))) ^ 2) * (thetaPsi (((q : ℂ) ^ 5)))))) := by
  let r : ℂ := Complex.exp ((Real.log q : ℂ) / 5)
  have hr0 : r ≠ 0 := by
    dsimp [r]
    exact Complex.exp_ne_zero _
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    rw [Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    have hreal : (((Real.log q : ℂ) / 5)).re = Real.log q / 5 := by
      simp
    rw [hreal]
    exact div_neg_of_neg_of_pos (Real.log_neg h0 h1) (by norm_num)
  have hr5 : r ^ 5 = (q : ℂ) := by
    dsimp [r]
    rw [← Complex.exp_nat_mul]
    have he : (↑(5 : ℕ) : ℂ) * ((Real.log q : ℂ) / 5) =
        (Real.log q : ℂ) := by norm_num <;> ring
    rw [he, ← Complex.ofReal_exp, Real.exp_log h0]
  have hq5 : ‖((q : ℂ) ^ 5)‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    exact pow_lt_one₀ h0.le h1 (by decide)
  have hpsi5 : thetaPsi ((q : ℂ) ^ 5) ≠ 0 := by
    rw [e192_psi_platform]
    exact RNotes.PartII.Chapter04.Entry_4_2_6.psi_ne_zero _
      (by exact hq5)
  have h25 : r ^ 25 = (q : ℂ) ^ 5 := by
    calc
      r ^ 25 = (r ^ 5) ^ 5 := by ring
      _ = (q : ℂ) ^ 5 := by rw [hr5]
  have hA :
      RNotes.ramanujanTheta (r ^ 15) (r ^ 10) =
        ramanujanTheta ((q : ℂ) ^ 2) ((q : ℂ) ^ 3) := by
    have h15 : r ^ 15 = (q : ℂ) ^ 3 := by
      calc
        r ^ 15 = (r ^ 5) ^ 3 := by ring
        _ = _ := by rw [hr5]
    have h10 : r ^ 10 = (q : ℂ) ^ 2 := by
      calc
        r ^ 10 = (r ^ 5) ^ 2 := by ring
        _ = _ := by rw [hr5]
    calc
      RNotes.ramanujanTheta (r ^ 15) (r ^ 10) =
          RNotes.ramanujanTheta ((q : ℂ) ^ 3) ((q : ℂ) ^ 2) := by
            rw [h15, h10]
      _ = RNotes.ramanujanTheta ((q : ℂ) ^ 2) ((q : ℂ) ^ 3) :=
        RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap _ _
      _ = _ := (e192_platform_theta _ _).symm
  have hB :
      RNotes.ramanujanTheta (r ^ 20) (r ^ 5) =
        ramanujanTheta (q : ℂ) ((q : ℂ) ^ 4) := by
    have h20 : r ^ 20 = (q : ℂ) ^ 4 := by
      calc
        r ^ 20 = (r ^ 5) ^ 4 := by ring
        _ = _ := by rw [hr5]
    calc
      RNotes.ramanujanTheta (r ^ 20) (r ^ 5) =
          RNotes.ramanujanTheta ((q : ℂ) ^ 4) (q : ℂ) := by
            rw [h20, hr5]
      _ = RNotes.ramanujanTheta (q : ℂ) ((q : ℂ) ^ 4) :=
        RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap _ _
      _ = _ := (e192_platform_theta _ _).symm
  have hc : thetaPsi r =
      r ^ 3 * thetaPsi ((q : ℂ) ^ 5) +
        ramanujanTheta ((q : ℂ) ^ 2) ((q : ℂ) ^ 3) +
          r * ramanujanTheta (q : ℂ) ((q : ℂ) ^ 4) := by
    rw [← h25, ← hA, ← hB]
    exact e192_core r hr
  change
    thetaPsi r / (r ^ 3 * thetaPsi ((q : ℂ) ^ 5)) =
      1 + ramanujanTheta ((q : ℂ) ^ 2) ((q : ℂ) ^ 3) /
            (r ^ 3 * thetaPsi ((q : ℂ) ^ 5)) +
          ramanujanTheta (q : ℂ) ((q : ℂ) ^ 4) /
            (r ^ 2 * thetaPsi ((q : ℂ) ^ 5))
  calc
    thetaPsi r / (r ^ 3 * thetaPsi ((q : ℂ) ^ 5)) =
        (r ^ 3 * thetaPsi ((q : ℂ) ^ 5) +
          ramanujanTheta ((q : ℂ) ^ 2) ((q : ℂ) ^ 3) +
            r * ramanujanTheta (q : ℂ) ((q : ℂ) ^ 4)) /
          (r ^ 3 * thetaPsi ((q : ℂ) ^ 5)) := by rw [hc]
    _ = 1 + ramanujanTheta ((q : ℂ) ^ 2) ((q : ℂ) ^ 3) /
          (r ^ 3 * thetaPsi ((q : ℂ) ^ 5)) +
        ramanujanTheta (q : ℂ) ((q : ℂ) ^ 4) /
          (r ^ 2 * thetaPsi ((q : ℂ) ^ 5)) := by
      field_simp [hr0, hpsi5]
