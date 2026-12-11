-- Prove2me | Definitions.hex_d2.hex_01.Def_RNotes_PartIII_Chapter09_Entry_9_4_2_CircularThreeCore
-- name    : RNotes_PartIII_Chapter09_Entry_9_4_2_CircularThreeCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:12:46.405106+00:00
-- url     : https://prove2.me/theorems/d201ec7e-a537-5e51-bf64-b04bc836aa35
-- title:
--   Lost Notebook formalization support module PartIII.Chapter09.Entry_9_4_2_CircularThreeCore
-- statement:
--   Support module `RNotes.PartIII.Chapter09.Entry_9_4_2_CircularThreeCore` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 46 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter09.Entry_9_4_2_CircularThreeCore of the rnote repository at 0b235231.

import Definitions.hex_e5.hex_d0.Def_RNotes_PartIII_Chapter09_Basic
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# RNOTE-942: the direct ternary circular-summation core

UNCOMPILED CANDIDATE. Source base:
`xiangyazi24/rnote@da28204c2c3d9fe383794d86e9511b6b1a305211`, Lean 4.28.0.
No Lean invocation, build, or kernel verification was performed by the author.

The theorem `circular_three_eq_hexTheta` proves the actual three-term left
side equals `thetaF a b * hexTheta (a*b)` on precisely `thetaDomain a b`.
`hexTheta` is independently defined as the A2 lattice theta series. This
file does NOT assert or assume its remaining identification with the psi
quotient in Entry 9.4.2.

Every exponent is natural; no division by a or b and no nonzero-parameter
hypothesis occurs. The proof is a determinant-three lattice reindexing,
followed by absolute summability and Fubini for complex series.
-/

namespace RNotes.PartIII.Chapter09.CircularThreeCore

open RNotes
open scoped BigOperators

noncomputable section

abbrev Triple := ℤ × (ℤ × ℤ)

def total (m : Triple) : ℤ := m.1 + m.2.1 + m.2.2

def forwardTotal (m : Triple) : ℕ :=
  thetaForwardExponent m.1 + thetaForwardExponent m.2.1 +
    thetaForwardExponent m.2.2

def backwardTotal (m : Triple) : ℕ :=
  thetaBackwardExponent m.1 + thetaBackwardExponent m.2.1 +
    thetaBackwardExponent m.2.2

def hexExponentInt (u v : ℤ) : ℤ := u ^ 2 - u * v + v ^ 2

theorem hexExponentInt_nonneg (u v : ℤ) : 0 ≤ hexExponentInt u v := by
  unfold hexExponentInt
  nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (u - v)]

def hexExponent (u v : ℤ) : ℕ := (hexExponentInt u v).toNat

theorem hexExponent_cast (u v : ℤ) :
    (hexExponent u v : ℤ) = hexExponentInt u v :=
  Int.toNat_of_nonneg (hexExponentInt_nonneg u v)

def energy (m : Triple) : ℕ :=
  hexExponent (m.1 - m.2.2) (m.2.1 - m.2.2)

theorem energy_cast (m : Triple) :
    (energy m : ℤ) =
      m.1 ^ 2 + m.2.1 ^ 2 + m.2.2 ^ 2 -
        m.1 * m.2.1 - m.1 * m.2.2 - m.2.1 * m.2.2 := by
  rw [energy, hexExponent_cast]
  unfold hexExponentInt
  ring

theorem forward_double (n : ℤ) :
    (2 : ℤ) * (thetaForwardExponent n : ℤ) = n * (n + 1) := by
  rw [thetaForwardExponent_cast]
  unfold thetaForwardInteger
  calc
    2 * (n * (n + 1) / 2) = (n * (n + 1) / 2) * 2 := by ring
    _ = n * (n + 1) := Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)

theorem backward_double (n : ℤ) :
    (2 : ℤ) * (thetaBackwardExponent n : ℤ) = n * (n - 1) := by
  rw [thetaBackwardExponent_cast]
  unfold thetaBackwardInteger
  have hd : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1 <;> (try rfl) <;> ring
  calc
    2 * (n * (n - 1) / 2) = (n * (n - 1) / 2) * 2 := by ring
    _ = n * (n - 1) := Int.ediv_mul_cancel hd

theorem forwardTotal_double (m : Triple) :
    (2 : ℤ) * (forwardTotal m : ℤ) =
      m.1 ^ 2 + m.2.1 ^ 2 + m.2.2 ^ 2 + total m := by
  simp only [forwardTotal, Nat.cast_add]
  dsimp [total]
  nlinarith [forward_double m.1, forward_double m.2.1,
    forward_double m.2.2]

theorem backwardTotal_double (m : Triple) :
    (2 : ℤ) * (backwardTotal m : ℤ) =
      m.1 ^ 2 + m.2.1 ^ 2 + m.2.2 ^ 2 - total m := by
  simp only [backwardTotal, Nat.cast_add]
  dsimp [total]
  nlinarith [backward_double m.1, backward_double m.2.1,
    backward_double m.2.2]

theorem central_forward (m : Triple) :
    2 * forwardTotal m + backwardTotal m =
      thetaForwardExponent (total m) + energy m := by
  apply Int.ofNat_inj.mp
  push_cast
  have hf := forwardTotal_double m
  have hb := backwardTotal_double m
  have ht := forward_double (total m)
  have he := energy_cast m
  dsimp [total] at hf hb ht ⊢
  nlinarith

theorem central_backward (m : Triple) :
    forwardTotal m + 2 * backwardTotal m =
      thetaBackwardExponent (total m) + energy m := by
  apply Int.ofNat_inj.mp
  push_cast
  have hf := forwardTotal_double m
  have hb := backwardTotal_double m
  have ht := backward_double (total m)
  have he := energy_cast m
  dsimp [total] at hf hb ht ⊢
  nlinarith

theorem positive_forward (m : Triple) :
    1 + 3 * forwardTotal m =
      thetaForwardExponent (total m + 1) + energy m := by
  apply Int.ofNat_inj.mp
  push_cast
  have hf := forwardTotal_double m
  have ht := forward_double (total m + 1)
  have he := energy_cast m
  dsimp [total] at hf ht ⊢
  nlinarith

theorem positive_backward (m : Triple) :
    2 * forwardTotal m + backwardTotal m =
      thetaBackwardExponent (total m + 1) + energy m := by
  apply Int.ofNat_inj.mp
  push_cast
  have hf := forwardTotal_double m
  have hb := backwardTotal_double m
  have ht := backward_double (total m + 1)
  have he := energy_cast m
  dsimp [total] at hf hb ht ⊢
  nlinarith

theorem negative_forward (m : Triple) :
    forwardTotal m + 2 * backwardTotal m =
      thetaForwardExponent (total m - 1) + energy m := by
  apply Int.ofNat_inj.mp
  push_cast
  have hf := forwardTotal_double m
  have hb := backwardTotal_double m
  have ht := forward_double (total m - 1)
  have he := energy_cast m
  dsimp [total] at hf hb ht ⊢
  nlinarith

theorem negative_backward (m : Triple) :
    1 + 3 * backwardTotal m =
      thetaBackwardExponent (total m - 1) + energy m := by
  apply Int.ofNat_inj.mp
  push_cast
  have hb := backwardTotal_double m
  have ht := backward_double (total m - 1)
  have he := energy_cast m
  dsimp [total] at hb ht ⊢
  nlinarith

/-! The actual bijection. The residues 0,1,2 encode shifts -1,0,1. -/

def residue (w : ℤ) : Fin 3 :=
  ⟨(w % 3).toNat, by
    have h0 := Int.emod_nonneg w (by norm_num : (3 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos w (by norm_num : (0 : ℤ) < 3)
    omega⟩

theorem residue_cast (w : ℤ) : ((residue w).val : ℤ) = w % 3 := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg w (by norm_num))

def circularMap (p : Fin 3 × Triple) : Triple :=
  (total p.2 + (p.1.val : ℤ) - 1,
    p.2.1 - p.2.2.2, p.2.2.1 - p.2.2.2)

def circularInv (c : Triple) : Fin 3 × Triple :=
  let w := c.1 - c.2.1 - c.2.2 + 1
  let z := w / 3
  (residue w, z + c.2.1, z + c.2.2, z)

def circularEquiv : (Fin 3 × Triple) ≃ Triple where
  toFun := circularMap
  invFun := circularInv
  left_inv p := by
    rcases p with ⟨r, x, y, z⟩
    have hr := r.isLt
    apply Prod.ext
    · apply Fin.ext
      apply Int.ofNat_inj.mp
      change ((residue _).val : ℤ) = (r.val : ℤ)
      rw [residue_cast]
      dsimp [circularMap, total]
      omega
    · change ((_, _, _) : Triple) = (x, y, z)
      dsimp [circularInv, circularMap, total]
      apply Prod.ext
      · dsimp only
        omega
      · apply Prod.ext <;> dsimp only <;> omega
  right_inv c := by
    rcases c with ⟨t, u, v⟩
    dsimp [circularMap, circularInv, total]
    rw [residue_cast]
    apply Prod.ext
    · dsimp only
      omega
    · apply Prod.ext <;> dsimp only <;> omega

def tripleTerm (A B : ℂ) (m : Triple) : ℂ :=
  ramanujanThetaTerm A B m.1 *
    (ramanujanThetaTerm A B m.2.1 * ramanujanThetaTerm A B m.2.2)

theorem tripleTerm_eq (A B : ℂ) (m : Triple) :
    tripleTerm A B m = A ^ forwardTotal m * B ^ backwardTotal m := by
  simp only [tripleTerm, ramanujanThetaTerm, forwardTotal, backwardTotal,
    pow_add]
  ring

def targetTerm (a b : ℂ) (c : Triple) : ℂ :=
  ramanujanThetaTerm a b c.1 * (a * b) ^ hexExponent c.2.1 c.2.2

def branchTerm (a b : ℂ) (r : Fin 3) (m : Triple) : ℂ :=
  if r = 0 then b * tripleTerm a (a ^ 2 * b ^ 3) m
  else if r = 1 then tripleTerm (a ^ 2 * b) (a * b ^ 2) m
  else a * tripleTerm (a ^ 3 * b ^ 2) b m

theorem centralTerm_eq (a b : ℂ) (m : Triple) :
    tripleTerm (a ^ 2 * b) (a * b ^ 2) m =
      ramanujanThetaTerm a b (total m) * (a * b) ^ energy m := by
  calc
    _ = a ^ (2 * forwardTotal m + backwardTotal m) *
        b ^ (forwardTotal m + 2 * backwardTotal m) := by
      rw [tripleTerm_eq]
      simp only [pow_add, pow_mul, mul_pow]
      ring
    _ = a ^ (thetaForwardExponent (total m) + energy m) *
        b ^ (thetaBackwardExponent (total m) + energy m) := by
      rw [central_forward, central_backward]
    _ = _ := by simp only [ramanujanThetaTerm, pow_add, mul_pow]; ring

theorem positiveTerm_eq (a b : ℂ) (m : Triple) :
    a * tripleTerm (a ^ 3 * b ^ 2) b m =
      ramanujanThetaTerm a b (total m + 1) * (a * b) ^ energy m := by
  calc
    _ = a ^ (1 + 3 * forwardTotal m) *
        b ^ (2 * forwardTotal m + backwardTotal m) := by
      rw [tripleTerm_eq]
      simp only [pow_add, pow_mul, mul_pow, pow_one]
      ring
    _ = a ^ (thetaForwardExponent (total m + 1) + energy m) *
        b ^ (thetaBackwardExponent (total m + 1) + energy m) := by
      rw [positive_forward, positive_backward]
    _ = _ := by simp only [ramanujanThetaTerm, pow_add, mul_pow]; ring

theorem negativeTerm_eq (a b : ℂ) (m : Triple) :
    b * tripleTerm a (a ^ 2 * b ^ 3) m =
      ramanujanThetaTerm a b (total m - 1) * (a * b) ^ energy m := by
  calc
    _ = a ^ (forwardTotal m + 2 * backwardTotal m) *
        b ^ (1 + 3 * backwardTotal m) := by
      rw [tripleTerm_eq]
      simp only [pow_add, pow_mul, mul_pow, pow_one]
      ring
    _ = a ^ (thetaForwardExponent (total m - 1) + energy m) *
        b ^ (thetaBackwardExponent (total m - 1) + energy m) := by
      rw [negative_forward, negative_backward]
    _ = _ := by simp only [ramanujanThetaTerm, pow_add, mul_pow]; ring

theorem branchTerm_eq_targetTerm (a b : ℂ) (p : Fin 3 × Triple) :
    branchTerm a b p.1 p.2 = targetTerm a b (circularEquiv p) := by
  rcases p with ⟨r, m⟩
  fin_cases r
  · simpa [branchTerm, circularEquiv, circularMap, targetTerm, energy]
      using negativeTerm_eq a b m
  · simpa [branchTerm, circularEquiv, circularMap, targetTerm, energy]
      using centralTerm_eq a b m
  · simpa [branchTerm, circularEquiv, circularMap, targetTerm, energy,
      add_sub_assoc]
      using positiveTerm_eq a b m

/-! Analytic assembly. -/

theorem tripleTerm_summable (A B : ℂ) (h : thetaDomain A B) :
    Summable (tripleTerm A B) := by
  let f : ℤ → ℂ := ramanujanThetaTerm A B
  let pair : ℤ × ℤ → ℂ := fun p => f p.1 * f p.2
  have hs : Summable f := thetaF_summable A B h
  have hn : Summable (fun n : ℤ => ‖f n‖) := hs.norm
  have hpair : Summable pair :=
    summable_mul_of_summable_norm (f := f) (g := f) hn hn
  have hpairNorm : Summable (fun p : ℤ × ℤ => ‖pair p‖) := hpair.norm
  change Summable (fun p : ℤ × (ℤ × ℤ) => f p.1 * pair p.2)
  exact summable_mul_of_summable_norm (f := f) (g := pair) hn hpairNorm

theorem tsum_tripleTerm (A B : ℂ) (h : thetaDomain A B) :
    (∑' m : Triple, tripleTerm A B m) = thetaF A B ^ 3 := by
  have hs := (thetaF_summable A B h).norm
  have hpair := summable_mul_of_summable_norm hs hs
  have h2 := tsum_mul_tsum_of_summable_norm hs hs
  have h3 := tsum_mul_tsum_of_summable_norm hs hpair.norm
  change (∑' m : Triple,
      ramanujanThetaTerm A B m.1 *
        (ramanujanThetaTerm A B m.2.1 * ramanujanThetaTerm A B m.2.2)) = _
  rw [← h3, ← h2]
  change thetaF A B * (thetaF A B * thetaF A B) = thetaF A B ^ 3
  ring

theorem domain_cube (a b : ℂ) (hab : thetaDomain a b) :
    ‖(a * b) ^ 3‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hab (by norm_num)

theorem domain_central (a b : ℂ) (hab : thetaDomain a b) :
    thetaDomain (a ^ 2 * b) (a * b ^ 2) := by
  unfold thetaDomain
  convert domain_cube a b hab using 1 <;> (try rfl) <;> congr 1 <;> ring

theorem domain_positive (a b : ℂ) (hab : thetaDomain a b) :
    thetaDomain (a ^ 3 * b ^ 2) b := by
  unfold thetaDomain
  convert domain_cube a b hab using 1 <;> (try rfl) <;> congr 1 <;> ring

theorem domain_negative (a b : ℂ) (hab : thetaDomain a b) :
    thetaDomain a (a ^ 2 * b ^ 3) := by
  unfold thetaDomain
  convert domain_cube a b hab using 1 <;> (try rfl) <;> congr 1 <;> ring

theorem branchTerm_summable (a b : ℂ) (hab : thetaDomain a b) (r : Fin 3) :
    Summable (branchTerm a b r) := by
  fin_cases r
  · first | exact (tripleTerm_summable a (a ^ 2 * b ^ 3) (domain_negative a b hab)).mul_left b
          | (have hsimpa_aux := (tripleTerm_summable a (a ^ 2 * b ^ 3) (domain_negative a b hab)).mul_left b; simp [branchTerm] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (tripleTerm_summable a (a ^ 2 * b ^ 3) (domain_negative a b hab)).mul_left b; simp [branchTerm] at hsimpa_aux ⊢; exact hsimpa_aux)
          | simpa [branchTerm] using (tripleTerm_summable a (a ^ 2 * b ^ 3) (domain_negative a b hab)).mul_left b
  · first | exact tripleTerm_summable (a ^ 2 * b) (a * b ^ 2) (domain_central a b hab) | (have hsimpa_aux := tripleTerm_summable (a ^ 2 * b) (a * b ^ 2) (domain_central a b hab); simp [branchTerm] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := tripleTerm_summable (a ^ 2 * b) (a * b ^ 2) (domain_central a b hab); simp [branchTerm] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [branchTerm] using tripleTerm_summable (a ^ 2 * b) (a * b ^ 2) (domain_central a b hab)
  · first | exact (tripleTerm_summable (a ^ 3 * b ^ 2) b (domain_positive a b hab)).mul_left a
          | (have hsimpa_aux := (tripleTerm_summable (a ^ 3 * b ^ 2) b (domain_positive a b hab)).mul_left a; simp [branchTerm] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (tripleTerm_summable (a ^ 3 * b ^ 2) b (domain_positive a b hab)).mul_left a; simp [branchTerm] at hsimpa_aux ⊢; exact hsimpa_aux)
          | simpa [branchTerm] using (tripleTerm_summable (a ^ 3 * b ^ 2) b (domain_positive a b hab)).mul_left a

theorem allBranches_summable (a b : ℂ) (hab : thetaDomain a b) :
    Summable (fun p : Fin 3 × Triple => branchTerm a b p.1 p.2) := by
  apply Summable.of_norm
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
    ⟨fun r => (branchTerm_summable a b hab r).norm, Summable.of_finite⟩

theorem targetTerm_summable (a b : ℂ) (hab : thetaDomain a b) :
    Summable (targetTerm a b) := by
  apply circularEquiv.summable_iff.mp
  exact (allBranches_summable a b hab).congr (branchTerm_eq_targetTerm a b)

def hexTheta (q : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, q ^ hexExponent p.1 p.2

theorem hexTheta_summable (q : ℂ) (hq : qDisk q) :
    Summable (fun p : ℤ × ℤ => q ^ hexExponent p.1 p.2) := by
  have h : thetaDomain q 1 := by simpa [thetaDomain, qDisk] using hq
  have hs := (targetTerm_summable q 1 h).prod_factor (0 : ℤ)
  simpa [targetTerm, ramanujanThetaTerm, thetaForwardExponent,
    thetaBackwardExponent] using hs

private theorem thetaF_swap (a b : ℂ) : thetaF a b = thetaF b a := by
  change (∑' n : ℤ, ramanujanThetaTerm a b n) =
    ∑' n : ℤ, ramanujanThetaTerm b a n
  calc
    _ = ∑' n : ℤ, ramanujanThetaTerm a b (-n) :=
      ((Equiv.neg ℤ).tsum_eq (ramanujanThetaTerm a b)).symm
    _ = _ := tsum_congr fun n => ramanujanThetaTerm_swap_neg a b n

/-- The genuinely proved circular part of Entry 9.4.2. The A2 theta factor
is independent of a and b; it only depends on their product. -/
theorem circular_three_eq_hexTheta (a b : ℂ) (hab : thetaDomain a b) :
    thetaF (a ^ 2 * b) (a * b ^ 2) ^ 3
      + a * thetaF b (a ^ 3 * b ^ 2) ^ 3
      + b * thetaF a (a ^ 2 * b ^ 3) ^ 3
      = thetaF a b * hexTheta (a * b) := by
  have hall := allBranches_summable a b hab
  have htarget := targetTerm_summable a b hab
  have hreindex :
      (∑' p : Fin 3 × Triple, branchTerm a b p.1 p.2) =
        ∑' c : Triple, targetTerm a b c := by
    calc
      _ = ∑' p : Fin 3 × Triple, targetTerm a b (circularEquiv p) :=
        tsum_congr (branchTerm_eq_targetTerm a b)
      _ = _ := circularEquiv.tsum_eq _
  have hleft :
      (∑' p : Fin 3 × Triple, branchTerm a b p.1 p.2) =
        b * thetaF a (a ^ 2 * b ^ 3) ^ 3 +
        thetaF (a ^ 2 * b) (a * b ^ 2) ^ 3 +
        a * thetaF b (a ^ 3 * b ^ 2) ^ 3 := by
    rw [hall.tsum_prod, tsum_fintype, Fin.sum_univ_three]
    simp only [branchTerm, show (0 : Fin 3) ≠ 1 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, if_true, if_false]
    simp only [tsum_mul_left]
    rw [tsum_tripleTerm a (a ^ 2 * b ^ 3) (domain_negative a b hab),
      tsum_tripleTerm (a ^ 2 * b) (a * b ^ 2) (domain_central a b hab),
      tsum_tripleTerm (a ^ 3 * b ^ 2) b (domain_positive a b hab),
      thetaF_swap (a ^ 3 * b ^ 2) b]
  have hright :
      (∑' c : Triple, targetTerm a b c) = thetaF a b * hexTheta (a * b) := by
    rw [htarget.tsum_prod]
    simp only [targetTerm, tsum_mul_left, tsum_mul_right]
    rfl
  calc
    _ = b * thetaF a (a ^ 2 * b ^ 3) ^ 3 +
        thetaF (a ^ 2 * b) (a * b ^ 2) ^ 3 +
        a * thetaF b (a ^ 3 * b ^ 2) ^ 3 := by ring
    _ = ∑' p : Fin 3 × Triple, branchTerm a b p.1 p.2 := hleft.symm
    _ = ∑' c : Triple, targetTerm a b c := hreindex
    _ = _ := hright

end

end RNotes.PartIII.Chapter09.CircularThreeCore


