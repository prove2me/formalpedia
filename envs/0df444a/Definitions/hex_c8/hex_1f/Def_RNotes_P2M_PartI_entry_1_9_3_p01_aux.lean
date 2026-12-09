-- Prove2me | Definitions.hex_c8.hex_1f.Def_RNotes_P2M_PartI_entry_1_9_3_p01_aux
-- name    : RNotes_P2M_PartI_entry_1_9_3_p01_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T19:58:48.370056+00:00
-- url     : https://prove2.me/theorems/c81fefd7-9211-5350-ae1c-dade9c5705e8
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_9_3_p01_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_9_3_p01_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 35 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_9_3_p01_aux of the rnote repository at 4dec592b.

import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Mathlib
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_52.hex_b2.Def_RNotes_P2M_PartI_entry_1_7_1_p03_aux

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Helper lemmas for Entry 1.9.3 (p01)

The five-dissection of `thetaPsi` used in Entry 1.9.3 is the private `e192_core`
of `entry_1_9_2_p01.lean`.  Since private declarations cannot be imported, the
whole dissection block (Lemmas 1-12 of that file) is restated here verbatim as
public declarations, so that `entry_1_9_3_p01.lean` can use `e192_core`.
-/
namespace RamanujanLostNotebook.PartI


def e192_tri (n : ℕ) : ℕ := n * (n + 1) / 2

theorem e192_twice (n : ℕ) :
    2 * e192_tri n = n * (n + 1) := by
  unfold e192_tri
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

theorem e192_choose (n : ℕ) :
    2 * Nat.choose n 2 + 2 * n = n * (n + 1) := by
  have ht := RNotes.forward_triangular_eq_choose_add n
  have he := e192_twice n
  dsimp only [e192_tri] at he
  omega

theorem e192_exponents (n : ℕ) :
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

theorem e192_row0 (r : ℂ) (n : ℕ) :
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

theorem e192_row4 (r : ℂ) (n : ℕ) :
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

theorem e192_row1 (r : ℂ) (n : ℕ) :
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

theorem e192_row3 (r : ℂ) (n : ℕ) :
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

theorem e192_row2 (r : ℂ) (n : ℕ) :
    r ^ 3 * (r ^ 25) ^ e192_tri n =
      r ^ e192_tri (5 * n + 2) := by
  calc
    _ = r ^ (3 + 25 * e192_tri n) := by
      rw [pow_add, pow_mul]
    _ = _ := by rw [(e192_exponents n).2.2.2.2]

def e192_modFiveEquiv : (Fin 5 × ℕ) ≃ ℕ where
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

theorem e192_tsum_modFive (f : ℕ → ℂ) (hf : Summable f) :
    (∑' n : ℕ, f n) =
      ∑ i : Fin 5, ∑' j : ℕ, f (i.val + 5 * j) := by
  have hs : Summable (fun p : Fin 5 × ℕ =>
      f (p.1.val + 5 * p.2)) :=
    e192_modFiveEquiv.summable_iff.mpr hf
  calc
    _ = ∑' p : Fin 5 × ℕ, f (p.1.val + 5 * p.2) :=
      (e192_modFiveEquiv.tsum_eq f).symm
    _ = _ := by rw [hs.tsum_prod, tsum_fintype]

theorem e192_thetaA (r : ℂ) (hr : ‖r‖ < 1) :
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

theorem e192_thetaB (r : ℂ) (hr : ‖r‖ < 1) :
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

theorem e192_psi_summable (r : ℂ) (hr : ‖r‖ < 1) :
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

theorem e192_core (r : ℂ) (hr : ‖r‖ < 1) :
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

theorem e192_psi_platform (z : ℂ) :
    thetaPsi z =
      RNotes.PartII.Chapter01.Entry_1_6_6.psi z := by
  unfold thetaPsi RNotes.PartII.Chapter01.Entry_1_6_6.psi
    RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm
  apply tsum_congr
  intro n
  congr 1

theorem e192_platform_theta (a b : ℂ) :
    ramanujanTheta a b = RNotes.ramanujanTheta a b := rfl

/-! ## The odd Schröter identity and the two product identities (A),(B) -/

/-- Nat exponent bookkeeping for the index shift. -/
theorem p93_B_succ (n : ℤ) :
    RNotes.thetaBackwardExponent (n + 1) = RNotes.thetaForwardExponent n := by
  apply Nat.cast_injective (R := ℤ)
  push_cast [RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
  nlinarith [RNotes.two_mul_thetaBackwardInteger (n + 1),
    RNotes.two_mul_thetaForwardInteger n]

theorem p93_FB_succ (n : ℤ) :
    RNotes.thetaForwardExponent (n + 1) + RNotes.thetaBackwardExponent n =
      2 * RNotes.thetaForwardExponent n + 1 := by
  apply Nat.cast_injective (R := ℤ)
  push_cast [RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
  nlinarith [RNotes.two_mul_thetaForwardInteger (n + 1),
    RNotes.two_mul_thetaBackwardInteger n, RNotes.two_mul_thetaForwardInteger n]

/-- Index shift: `term(a,b,n+1) = a * term(a^2 b, a⁻¹, n)`. -/
theorem p93_term_succ (a b : ℂ) (ha : a ≠ 0) (n : ℤ) :
    RNotes.ramanujanThetaTerm a b (n + 1) =
      a * RNotes.ramanujanThetaTerm (a ^ 2 * b) a⁻¹ n := by
  have key : ∀ F B F1 : ℕ, F1 + B = 2 * F + 1 →
      a ^ F1 * b ^ F * a ^ B = a * ((a ^ 2 * b) ^ F * a⁻¹ ^ B) * a ^ B := by
    intro F B F1 h
    have hinv : a⁻¹ ^ B * a ^ B = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha, one_pow]
    calc a ^ F1 * b ^ F * a ^ B = a ^ (F1 + B) * b ^ F := by rw [pow_add]; ring
      _ = a ^ (2 * F + 1) * b ^ F := by rw [h]
      _ = a * (a ^ 2 * b) ^ F * (a⁻¹ ^ B * a ^ B) := by
          rw [hinv, mul_pow, ← pow_mul]; ring
      _ = _ := by ring
  apply mul_right_cancel₀ (pow_ne_zero (RNotes.thetaBackwardExponent n) ha)
  simp only [RNotes.ramanujanThetaTerm]
  rw [p93_B_succ n]
  exact key _ _ _ (p93_FB_succ n)

/-- Odd lattice transport, reduced to the even one `p71_transport`. -/
theorem p93_transport_odd (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (habcd : a * b = c * d) (u v : ℤ) :
    RNotes.ramanujanThetaTerm a b (u + v + 1) * RNotes.ramanujanThetaTerm c d (u - v) =
      a * (RNotes.ramanujanThetaTerm (a ^ 2 * b * c) (a⁻¹ * d) u *
        RNotes.ramanujanThetaTerm (a ^ 2 * b * d) (a⁻¹ * c) v) := by
  have h' : a ^ 2 * b * a⁻¹ = c * d := by
    rw [show a ^ 2 * b * a⁻¹ = a * b * (a * a⁻¹) by ring, mul_inv_cancel₀ ha, mul_one, habcd]
  rw [p93_term_succ a b ha (u + v), mul_assoc,
    p71_transport (a ^ 2 * b) a⁻¹ c d (mul_ne_zero (pow_ne_zero 2 ha) hb)
      (inv_ne_zero ha) hc hd h']

/-- The odd Schröter identity: `f(a,b)f(c,d) - f(-a,-b)f(-c,-d) = 2 a f(b/c, a c^2 d) f(b/d, a c d^2)`. -/
theorem p93_schroeter_odd (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (habcd : a * b = c * d) (hab : ‖a * b‖ < 1) :
    RNotes.ramanujanTheta a b * RNotes.ramanujanTheta c d -
        RNotes.ramanujanTheta (-a) (-b) * RNotes.ramanujanTheta (-c) (-d) =
      2 * a * RNotes.ramanujanTheta (b / c) (a * c ^ 2 * d) *
        RNotes.ramanujanTheta (b / d) (a * c * d ^ 2) := by
  have hcd : ‖c * d‖ < 1 := by rw [← habcd]; exact hab
  have hsq : ‖a * b * (c * d)‖ < 1 := by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hab hcd.le
  have s1 := RNotes.thetaSummable_of_norm_mul_lt_one a b hab
  have s2 := RNotes.thetaSummable_of_norm_mul_lt_one c d hcd
  have s3 := RNotes.thetaSummable_of_norm_mul_lt_one (-a) (-b) (by rwa [neg_mul_neg])
  have s4 := RNotes.thetaSummable_of_norm_mul_lt_one (-c) (-d) (by rwa [neg_mul_neg])
  have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have s5 := RNotes.thetaSummable_of_norm_mul_lt_one (a ^ 2 * b * c) (a⁻¹ * d)
    (by rwa [show a ^ 2 * b * c * (a⁻¹ * d) = a * b * (c * d) * (a * a⁻¹) by ring,
      hinv, mul_one])
  have s6 := RNotes.thetaSummable_of_norm_mul_lt_one (a ^ 2 * b * d) (a⁻¹ * c)
    (by rwa [show a ^ 2 * b * d * (a⁻¹ * c) = a * b * (c * d) * (a * a⁻¹) by ring,
      hinv, mul_one])
  have h12 := summable_mul_of_summable_norm s1.norm s2.norm
  have h34 := summable_mul_of_summable_norm s3.norm s4.norm
  have e1 : a ^ 2 * b * c = a * c ^ 2 * d := by linear_combination (a * c) * habcd
  have e3 : a ^ 2 * b * d = a * c * d ^ 2 := by linear_combination (a * d) * habcd
  have e2 : a⁻¹ * d = b / c := by
    rw [eq_div_iff hc]
    calc a⁻¹ * d * c = a⁻¹ * (c * d) := by ring
      _ = b := by rw [← habcd, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have e4 : a⁻¹ * c = b / d := by
    rw [eq_div_iff hd]
    calc a⁻¹ * c * d = a⁻¹ * (c * d) := by ring
      _ = b := by rw [← habcd, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  let G : ℤ × ℤ → ℂ := fun p => if Even (p.1 + p.2) then 0 else
      2 * (RNotes.ramanujanThetaTerm a b p.1 * RNotes.ramanujanThetaTerm c d p.2)
  have hpt : ∀ p : ℤ × ℤ,
      RNotes.ramanujanThetaTerm a b p.1 * RNotes.ramanujanThetaTerm c d p.2 -
        RNotes.ramanujanThetaTerm (-a) (-b) p.1 * RNotes.ramanujanThetaTerm (-c) (-d) p.2
          = G p := by
    intro p
    have hm := p71_eps_mul p.1 p.2
    rw [p71_term_neg a b, p71_term_neg c d]
    dsimp only [G]
    split_ifs with h
    · have he := p71_one_add_eps_even (p.1 + p.2) (even_iff_two_dvd.mp h)
      linear_combination
        (-(RNotes.ramanujanThetaTerm a b p.1 * RNotes.ramanujanThetaTerm c d p.2)) * hm +
        (-(RNotes.ramanujanThetaTerm a b p.1 * RNotes.ramanujanThetaTerm c d p.2)) * he
    · have he := p71_one_add_eps_odd (p.1 + p.2) (fun h2 => h (even_iff_two_dvd.mpr h2))
      linear_combination
        (-(RNotes.ramanujanThetaTerm a b p.1 * RNotes.ramanujanThetaTerm c d p.2)) * hm +
        (-(RNotes.ramanujanThetaTerm a b p.1 * RNotes.ramanujanThetaTerm c d p.2)) * he
  have hshift : (∑' p : ℤ × ℤ, G p) = ∑' p : ℤ × ℤ, G (p.1 + 1, p.2) :=
    ((Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)).tsum_eq G).symm
  have hH : ∀ p : ℤ × ℤ, ¬ 2 ∣ p.1 + p.2 → G (p.1 + 1, p.2) = 0 := by
    intro p h
    dsimp only [G]
    split_ifs with h'
    · rfl
    · exfalso; rw [even_iff_two_dvd] at h'; omega
  calc _ = (∑' p : ℤ × ℤ, RNotes.ramanujanThetaTerm a b p.1 *
            RNotes.ramanujanThetaTerm c d p.2) -
        ∑' p : ℤ × ℤ, RNotes.ramanujanThetaTerm (-a) (-b) p.1 *
            RNotes.ramanujanThetaTerm (-c) (-d) p.2 := by
        rw [← Summable.tsum_mul_tsum s1 s2 h12, ← Summable.tsum_mul_tsum s3 s4 h34]; rfl
    _ = ∑' p, G p := by rw [← Summable.tsum_sub h12 h34]; exact tsum_congr hpt
    _ = ∑' p : ℤ × ℤ, G (p.1 + 1, p.2) := hshift
    _ = ∑' x : ℤ × ℤ, G (x.1 + x.2 + 1, x.1 - x.2) :=
        p71_tsum_even (fun p : ℤ × ℤ => G (p.1 + 1, p.2)) hH
    _ = ∑' x : ℤ × ℤ, 2 * a * RNotes.ramanujanThetaTerm (a ^ 2 * b * c) (a⁻¹ * d) x.1 *
          RNotes.ramanujanThetaTerm (a ^ 2 * b * d) (a⁻¹ * c) x.2 := by
        refine tsum_congr fun x => ?_
        dsimp only [G]
        split_ifs with h
        · exfalso; rw [even_iff_two_dvd] at h; omega
        · rw [p93_transport_odd a b c d ha hb hc hd habcd]; ring
    _ = 2 * a * RNotes.ramanujanTheta (a ^ 2 * b * c) (a⁻¹ * d) *
          RNotes.ramanujanTheta (a ^ 2 * b * d) (a⁻¹ * c) :=
        RNotes.SecondIdentity.weightedProduct (2 * a) _ _ _ _ s5 s6
    _ = _ := by
        rw [e1, e2, e3, e4, RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap (a * c ^ 2 * d),
          RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap (a * c * d ^ 2)]

/-- Identity (A): `T - S = f(-q,-q^4) f(q^2,q^3)`. -/
theorem p93_A (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    RNotes.ramanujanTheta (-(q ^ 3)) (-(q ^ 7)) * RNotes.ramanujanTheta (-(q ^ 4)) (-(q ^ 6)) -
        q * RNotes.ramanujanTheta (-q) (-(q ^ 9)) * RNotes.ramanujanTheta (-(q ^ 2)) (-(q ^ 8)) =
      RNotes.ramanujanTheta (-q) (-(q ^ 4)) * RNotes.ramanujanTheta (q ^ 2) (q ^ 3) := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hab : ‖q * q ^ 4‖ < 1 := by rw [show q * q ^ 4 = q ^ 5 by ring]; exact hq5
  have hev := p71_schroeter q (q ^ 4) (-(q ^ 2)) (-(q ^ 3)) hq0 (pow_ne_zero _ hq0)
      (neg_ne_zero.mpr (pow_ne_zero _ hq0)) (neg_ne_zero.mpr (pow_ne_zero _ hq0)) (by ring) hab
  have hod := p93_schroeter_odd q (q ^ 4) (-(q ^ 2)) (-(q ^ 3)) hq0 (pow_ne_zero _ hq0)
      (neg_ne_zero.mpr (pow_ne_zero _ hq0)) (neg_ne_zero.mpr (pow_ne_zero _ hq0)) (by ring) hab
  have hq2 : -q ^ 2 ≠ 0 := by simp [pow_ne_zero 2 hq0]
  have hq3 : -q ^ 3 ≠ 0 := by simp [pow_ne_zero 3 hq0]
  have e1 : q * -q ^ 2 = -(q ^ 3) := by ring
  have e2 : q ^ 4 * -q ^ 3 = -(q ^ 7) := by ring
  have e3 : q * -q ^ 3 = -(q ^ 4) := by ring
  have e4 : q ^ 4 * -q ^ 2 = -(q ^ 6) := by ring
  have e5 : q ^ 4 / -q ^ 2 = -(q ^ 2) := by rw [div_eq_iff hq2]; ring
  have e6 : q * (-q ^ 2) ^ 2 * -q ^ 3 = -(q ^ 8) := by ring
  have e7 : q ^ 4 / -q ^ 3 = -q := by rw [div_eq_iff hq3]; ring
  have e8 : q * -q ^ 2 * (-q ^ 3) ^ 2 = -(q ^ 9) := by ring
  simp only [e1, e2, e3, e4, neg_neg] at hev
  simp only [e5, e6, e7, e8, neg_neg] at hod
  linear_combination (hod - hev) / 2

/-- Identity (B): `T + S = f(-q^2,-q^3) f(q,q^4)`. -/
theorem p93_B (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    RNotes.ramanujanTheta (-(q ^ 3)) (-(q ^ 7)) * RNotes.ramanujanTheta (-(q ^ 4)) (-(q ^ 6)) +
        q * RNotes.ramanujanTheta (-q) (-(q ^ 9)) * RNotes.ramanujanTheta (-(q ^ 2)) (-(q ^ 8)) =
      RNotes.ramanujanTheta (-(q ^ 2)) (-(q ^ 3)) * RNotes.ramanujanTheta q (q ^ 4) := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hab : ‖q * q ^ 4‖ < 1 := by rw [show q * q ^ 4 = q ^ 5 by ring]; exact hq5
  have hev := p71_schroeter q (q ^ 4) (-(q ^ 2)) (-(q ^ 3)) hq0 (pow_ne_zero _ hq0)
      (neg_ne_zero.mpr (pow_ne_zero _ hq0)) (neg_ne_zero.mpr (pow_ne_zero _ hq0)) (by ring) hab
  have hod := p93_schroeter_odd q (q ^ 4) (-(q ^ 2)) (-(q ^ 3)) hq0 (pow_ne_zero _ hq0)
      (neg_ne_zero.mpr (pow_ne_zero _ hq0)) (neg_ne_zero.mpr (pow_ne_zero _ hq0)) (by ring) hab
  have hq2 : -q ^ 2 ≠ 0 := by simp [pow_ne_zero 2 hq0]
  have hq3 : -q ^ 3 ≠ 0 := by simp [pow_ne_zero 3 hq0]
  have e1 : q * -q ^ 2 = -(q ^ 3) := by ring
  have e2 : q ^ 4 * -q ^ 3 = -(q ^ 7) := by ring
  have e3 : q * -q ^ 3 = -(q ^ 4) := by ring
  have e4 : q ^ 4 * -q ^ 2 = -(q ^ 6) := by ring
  have e5 : q ^ 4 / -q ^ 2 = -(q ^ 2) := by rw [div_eq_iff hq2]; ring
  have e6 : q * (-q ^ 2) ^ 2 * -q ^ 3 = -(q ^ 8) := by ring
  have e7 : q ^ 4 / -q ^ 3 = -q := by rw [div_eq_iff hq3]; ring
  have e8 : q * -q ^ 2 * (-q ^ 3) ^ 2 = -(q ^ 9) := by ring
  simp only [e1, e2, e3, e4, neg_neg] at hev
  simp only [e5, e6, e7, e8, neg_neg] at hod
  linear_combination -(hev + hod) / 2

/-! ## Product forms: the base-10 products and the theta constants -/

/-- `(q^i;q^5)_∞ = (q^i;q^10)_∞ (q^{i+5};q^10)_∞`. -/
theorem p93_split5 (q : ℂ) (hq : ‖q‖ < 1) (i : ℕ) :
    RNotes.qPochhammerInfinity (q ^ i) (q ^ 5) =
      RNotes.qPochhammerInfinity (q ^ i) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ (i + 5)) (q ^ 10) := by
  have hq5 : ‖q ^ 5‖ < 1 := p71_normPow q hq 5 (by norm_num)
  have h := RNotes.qPochhammerInfinity_even_odd (q ^ i) (q ^ 5) hq5
  simpa only [← pow_mul, ← pow_add, Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using h

/-- `(q^i;q^5)_∞ * (-q^i;q^5)_∞ = (q^{2i};q^10)_∞`. -/
theorem p93_mul_neg5 (q : ℂ) (hq : ‖q‖ < 1) (i : ℕ) :
    RNotes.qPochhammerInfinity (q ^ i) (q ^ 5) *
        RNotes.qPochhammerInfinity (-(q ^ i)) (q ^ 5) =
      RNotes.qPochhammerInfinity (q ^ (2 * i)) (q ^ 10) := by
  have hq5 : ‖q ^ 5‖ < 1 := p71_normPow q hq 5 (by norm_num)
  have h := RNotes.qPochhammerInfinity_mul_neg (q ^ i) (q ^ 5) hq5
  simpa only [← pow_mul, ← pow_add, Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using h

/-- `f(-q^3,-q^7) = p3 p7 p10`. -/
theorem p93_theta_negq3_negq7 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanTheta (-(q ^ 3)) (-(q ^ 7)) =
      RNotes.qPochhammerInfinity (q ^ 3) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 7) (q ^ 10) *
          RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) := by
  have h := p71_jtpNeg q hq0 hq 3 7 (by norm_num)
  simpa only [Nat.reduceAdd, e192_platform_theta, pow_one] using h

/-- `f(-q^4,-q^6) = p4 p6 p10`. -/
theorem p93_theta_negq4_negq6 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanTheta (-(q ^ 4)) (-(q ^ 6)) =
      RNotes.qPochhammerInfinity (q ^ 4) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 6) (q ^ 10) *
          RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) := by
  have h := p71_jtpNeg q hq0 hq 4 6 (by norm_num)
  simpa only [Nat.reduceAdd, e192_platform_theta, pow_one] using h

/-- `f(-q,-q^9) = p1 p9 p10`. -/
theorem p93_theta_negq_negq9 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanTheta (-q) (-(q ^ 9)) =
      RNotes.qPochhammerInfinity (q ^ 1) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 9) (q ^ 10) *
          RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) := by
  have h := p71_jtpNeg q hq0 hq 1 9 (by norm_num)
  simpa only [Nat.reduceAdd, e192_platform_theta, pow_one] using h

/-- `f(-q^2,-q^8) = p2 p8 p10`. -/
theorem p93_theta_negq2_negq8 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanTheta (-(q ^ 2)) (-(q ^ 8)) =
      RNotes.qPochhammerInfinity (q ^ 2) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 8) (q ^ 10) *
          RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) := by
  have h := p71_jtpNeg q hq0 hq 2 8 (by norm_num)
  simpa only [Nat.reduceAdd, e192_platform_theta, pow_one] using h

/-- `f(-q,-q^4) = p1 p6 p4 p9 p5 p10`. -/
theorem p93_theta_negq_negq4 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanTheta (-q) (-(q ^ 4)) =
      RNotes.qPochhammerInfinity (q ^ 1) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 6) (q ^ 10) *
          RNotes.qPochhammerInfinity (q ^ 4) (q ^ 10) *
            RNotes.qPochhammerInfinity (q ^ 9) (q ^ 10) *
              RNotes.qPochhammerInfinity (q ^ 5) (q ^ 10) *
                RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) := by
  have h := p71_jtpNeg q hq0 hq 1 4 (by norm_num)
  simp only [pow_one, Nat.reduceAdd] at h
  rw [e192_platform_theta]
  have hs1 := p93_split5 q hq 1
  have hs4 := p93_split5 q hq 4
  have hs5 := p93_split5 q hq 5
  simp only [pow_one, Nat.reduceAdd] at hs1 hs4 hs5
  rw [h, hs1, hs4, hs5]
  ring

/-- `f(-q^2,-q^3) = p2 p7 p3 p8 p5 p10`. -/
theorem p93_theta_negq2_negq3 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanTheta (-(q ^ 2)) (-(q ^ 3)) =
      RNotes.qPochhammerInfinity (q ^ 2) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 7) (q ^ 10) *
          RNotes.qPochhammerInfinity (q ^ 3) (q ^ 10) *
            RNotes.qPochhammerInfinity (q ^ 8) (q ^ 10) *
              RNotes.qPochhammerInfinity (q ^ 5) (q ^ 10) *
                RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) := by
  have h := p71_jtpNeg q hq0 hq 2 3 (by norm_num)
  simp only [Nat.reduceAdd] at h
  rw [e192_platform_theta]
  have hs2 := p93_split5 q hq 2
  have hs3 := p93_split5 q hq 3
  have hs5 := p93_split5 q hq 5
  simp only [Nat.reduceAdd] at hs2 hs3 hs5
  rw [h, hs2, hs3, hs5]
  ring

/-- `f(q,q^4) = p2 p8 p5 p10 / (p1 p6 p4 p9)`. -/
theorem p93_theta_qq4 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanTheta q (q ^ 4) =
      RNotes.qPochhammerInfinity (q ^ 2) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 8) (q ^ 10) *
          RNotes.qPochhammerInfinity (q ^ 5) (q ^ 10) *
            RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) /
        (RNotes.qPochhammerInfinity q (q ^ 5) *
          RNotes.qPochhammerInfinity (q ^ 4) (q ^ 5)) := by
  have h := p71_jtpPos q hq0 hq 1 4 (by norm_num)
  simp only [pow_one, Nat.reduceAdd] at h
  rw [e192_platform_theta]
  have hs5 := p93_split5 q hq 5
  simp only [Nat.reduceAdd] at hs5
  rw [h, hs5]
  have h1 : RNotes.qPochhammerInfinity q (q ^ 5) ≠ 0 := by
    simpa only [pow_one] using p71_qPoch_ne q hq0 hq 1 5 (by norm_num) (by norm_num)
  have h4 : RNotes.qPochhammerInfinity (q ^ 4) (q ^ 5) ≠ 0 :=
    p71_qPoch_ne q hq0 hq 4 5 (by norm_num) (by norm_num)
  have h1n := p93_mul_neg5 q hq 1
  have h4n := p93_mul_neg5 q hq 4
  simp only [pow_one, Nat.reduceAdd, Nat.reduceMul] at h1n h4n
  field_simp [h1, h4]
  rw [← h1n, ← h4n]
  ring

/-- `f(q^2,q^3) = p4 p6 p5 p10 / (p2 p7 p3 p8)`. -/
theorem p93_theta_q2q3 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanTheta (q ^ 2) (q ^ 3) =
      RNotes.qPochhammerInfinity (q ^ 4) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 6) (q ^ 10) *
          RNotes.qPochhammerInfinity (q ^ 5) (q ^ 10) *
            RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) /
        (RNotes.qPochhammerInfinity (q ^ 2) (q ^ 5) *
          RNotes.qPochhammerInfinity (q ^ 3) (q ^ 5)) := by
  have h := p71_jtpPos q hq0 hq 2 3 (by norm_num)
  simp only [Nat.reduceAdd] at h
  rw [e192_platform_theta]
  have hs5 := p93_split5 q hq 5
  simp only [Nat.reduceAdd] at hs5
  rw [h, hs5]
  have h2 : RNotes.qPochhammerInfinity (q ^ 2) (q ^ 5) ≠ 0 :=
    p71_qPoch_ne q hq0 hq 2 5 (by norm_num) (by norm_num)
  have h3 : RNotes.qPochhammerInfinity (q ^ 3) (q ^ 5) ≠ 0 :=
    p71_qPoch_ne q hq0 hq 3 5 (by norm_num) (by norm_num)
  have h2n := p93_mul_neg5 q hq 2
  have h3n := p93_mul_neg5 q hq 3
  simp only [Nat.reduceMul] at h2n h3n
  field_simp [h2, h3]
  rw [← h2n, ← h3n]
  ring

/-- `thetaPsi (q^5) = p10 / p5`. -/
theorem p93_psi5 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    thetaPsi (q ^ 5) =
      RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) /
        RNotes.qPochhammerInfinity (q ^ 5) (q ^ 10) := by
  have hq5 : ‖q ^ 5‖ < 1 := p71_normPow q hq 5 (by norm_num)
  have h10 : (q ^ 5) ^ 2 = q ^ 10 := by ring
  rw [e192_psi_platform]
  rw [RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct (q ^ 5) hq5]
  rw [h10]
  have hs5 := p93_split5 q hq 5
  simp only [Nat.reduceAdd] at hs5
  have hmul := RNotes.qPochhammerInfinity_mul_neg (q ^ 5) (q ^ 5) hq5
  rw [h10] at hmul
  have hq5p : RNotes.qPochhammerInfinity (q ^ 5) (q ^ 10) ≠ 0 :=
    p71_qPoch_ne q hq0 hq 5 10 (by norm_num) (by norm_num)
  have hq10p : RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) ≠ 0 :=
    p71_qPoch_ne q hq0 hq 10 10 (by norm_num) (by norm_num)
  have hq5s : RNotes.qPochhammerInfinity (q ^ 5) (q ^ 5) ≠ 0 := by
    rw [hs5]; exact mul_ne_zero hq5p hq10p
  have hneg : RNotes.qPochhammerInfinity (-(q ^ 5)) (q ^ 5) =
      RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) /
        RNotes.qPochhammerInfinity (q ^ 5) (q ^ 5) := by
    rw [eq_div_iff hq5s, mul_comm]
    exact hmul
  rw [hneg, hs5, mul_comm (RNotes.qPochhammerInfinity (q ^ 5) (q ^ 10)),
    ← div_div, div_self hq10p, mul_one_div]


