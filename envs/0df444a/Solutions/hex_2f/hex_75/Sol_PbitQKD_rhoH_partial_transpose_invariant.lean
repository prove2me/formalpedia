-- Prove2me | solution 1 for PbitQKD.rhoH_partial_transpose_invariant
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:14.977991+00:00
-- url     : https://prove2.me/submissions/1a6fa1af-07ae-42a9-8d52-9b34ca3a7fe2

import Mathlib
import Definitions.hex_df.hex_7a.Def_PbitQKD_RhoH

open Matrix PbitQKD
open scoped ComplexOrder Kronecker

noncomputable section

-- Matrix units on a pair of qubits, and their diagonal and exchange combinations.
private def unitEntry (a b c d : Fin 2) (x y : Q2) : ℂ :=
  ket2 a b x * ket2 c d y

private def diagPair (b d : Fin 2) (x y : Q2) : ℂ :=
  unitEntry 0 b 0 b x y + unitEntry 1 d 1 d x y

private def exchange (b d : Fin 2) (x y : Q2) : ℂ :=
  unitEntry 0 b 1 d x y + unitEntry 1 d 0 b x y

private def zDiag (x y : Q2) : ℂ :=
  unitEntry 0 0 0 0 x y - unitEntry 1 1 1 1 x y

private lemma swap_unit (a b c d : Fin 2) (x y : Q2) :
    unitEntry a b c d (x.1, y.2) (y.1, x.2) = unitEntry a d c b x y := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  simp only [unitEntry, ket2, Prod.mk.injEq, ite_mul, one_mul, zero_mul, ← ite_and]
  simp only [and_assoc, and_left_comm, and_comm]

private lemma realKet (a b : Fin 2) (x : Q2) :
    star (ket2 a b x) = ket2 a b x := by
  unfold ket2
  split <;> simp

private lemma bellScale (v : Q2 → ℂ) (x y : Q2) :
    proj (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • v) x y = v x * star (v y) / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [proj, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← h]
  ring

private lemma bellEntries (x y : Q2) :
    proj (bell 0) x y = (diagPair 0 1 x y + exchange 0 1 x y) / 2 ∧
    proj (bell 1) x y = (diagPair 0 1 x y - exchange 0 1 x y) / 2 ∧
    proj (bell 2) x y = (diagPair 1 0 x y + exchange 1 0 x y) / 2 ∧
    proj (bell 3) x y = (diagPair 1 0 x y - exchange 1 0 x y) / 2 := by
  simp only [bell, cons_val_zero, cons_val_one, cons_val_two, cons_val_three, head_cons,
    tail_cons, bellScale, Pi.add_apply, Pi.sub_apply, star_add, star_sub, realKet,
    diagPair, exchange, unitEntry]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma chiEntry (a b : ℝ) (x y : Q2) :
    proj ((1 / 2 : ℂ) • ((a : ℂ) • ket2 0 0 + (b : ℂ) • ket2 1 1)) x y =
      (((a ^ 2 : ℝ) : ℂ) * unitEntry 0 0 0 0 x y +
       ((b ^ 2 : ℝ) : ℂ) * unitEntry 1 1 1 1 x y +
       ((a * b : ℝ) : ℂ) * exchange 0 1 x y) / 4 := by
  simp only [proj, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    star_mul, star_add, realKet, Complex.star_def, Complex.conj_ofReal, map_div₀, map_one,
    map_ofNat, Complex.ofReal_mul, Complex.ofReal_pow, exchange, unitEntry]
  ring

private lemma shieldEntries (x y : Q2) :
    shieldState 0 x y + shieldState 1 x y = (diagPair 0 1 x y + diagPair 1 0 x y) / 2 ∧
    shieldState 0 x y - shieldState 1 x y = (zDiag x y + exchange 1 0 x y) / 2 ∧
    shieldState 2 x y + shieldState 3 x y = diagPair 0 1 x y ∧
    shieldState 2 x y - shieldState 3 x y =
      (Real.sqrt 2 : ℂ) * (zDiag x y + exchange 0 1 x y) / 2 := by
  have h₁ : 0 ≤ 2 + Real.sqrt 2 := by positivity
  have h₂ : 0 ≤ 2 - Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hab : Real.sqrt (2 + Real.sqrt 2) * Real.sqrt (2 - Real.sqrt 2) = Real.sqrt 2 := by
    rw [← Real.sqrt_mul h₁]
    congr 1
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hk (a b : Fin 2) : proj (ket2 a b) x y = unitEntry a b a b x y := by
    simp only [proj, vecMulVec_apply, Pi.star_apply, realKet, unitEntry]
  have hm : chiMinus = (1 / 2 : ℂ) •
      (((Real.sqrt (2 - Real.sqrt 2) : ℝ) : ℂ) • ket2 0 0 +
       ((-Real.sqrt (2 + Real.sqrt 2) : ℝ) : ℂ) • ket2 1 1) := by
    simp [chiMinus, sub_eq_add_neg]
  obtain ⟨_, _, h2, h3⟩ := bellEntries x y
  simp only [shieldState, cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
    head_cons, tail_cons, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h2, h3, hk,
    hm, chiPlus, chiEntry]
  simp only [neg_sq, Real.sq_sqrt h₁, Real.sq_sqrt h₂, mul_neg,
    mul_comm (Real.sqrt (2 - Real.sqrt 2)) (Real.sqrt (2 + Real.sqrt 2)), hab,
    diagPair, zDiag, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_ofNat]
  exact ⟨by ring, by ring, by ring, by ring⟩

-- Pairing the two signs in each Bell sector separates diagonal and exchange blocks.
private lemma rhoBlocks (p : ℝ) (x y u v : Q2) :
    rhoH p 0 (x,u) (y,v) =
      (p : ℂ) / 4 * (diagPair 0 1 x y * (shieldState 0 u v + shieldState 1 u v) +
        exchange 0 1 x y * (shieldState 0 u v - shieldState 1 u v)) +
      (1 - (p : ℂ)) / 4 * (diagPair 1 0 x y * (shieldState 2 u v + shieldState 3 u v) +
        exchange 1 0 x y * (shieldState 2 u v - shieldState 3 u v)) := by
  obtain ⟨h0, h1, h2, h3⟩ := bellEntries x y
  simp only [rhoH, sub_zero, zero_div, Complex.ofReal_zero, Complex.ofReal_one, zero_smul,
    one_smul, add_zero, Fin.sum_univ_four, Matrix.add_apply, Matrix.zero_apply,
    Matrix.smul_apply, smul_eq_mul,
    kronecker_apply, weightQ, cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
    head_cons, tail_cons, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat,
    h0, h1, h2, h3]
  ring

private lemma balancedEntry (p : ℝ) (hp : (1 - (p : ℂ)) * Real.sqrt 2 = p)
    (x y u v : Q2) :
    rhoH p 0 (x,u) (y,v) =
      (p : ℂ) / 8 * (diagPair 0 1 x y * (diagPair 0 1 u v + diagPair 1 0 u v) +
        (exchange 0 1 x y * (zDiag u v + exchange 1 0 u v) +
         exchange 1 0 x y * (zDiag u v + exchange 0 1 u v))) +
      (1 - (p : ℂ)) / 4 * (diagPair 1 0 x y * diagPair 0 1 u v) := by
  obtain ⟨h0, h1, h2, h3⟩ := shieldEntries u v
  rw [rhoBlocks, h0, h1, h2, h3]
  linear_combination exchange 1 0 x y * (zDiag u v + exchange 0 1 u v) / 8 * hp

private lemma invariant (p : ℝ) (hp : (1 - (p : ℂ)) * Real.sqrt 2 = p) :
    ptBob (rhoH p 0) = rhoH p 0 := by
  apply Matrix.ext
  rintro ⟨x,u⟩ ⟨y,v⟩
  simp only [ptBob, balancedEntry p hp, diagPair, zDiag, exchange, swap_unit]
  rw [add_comm (_ * (_ + _)) (_ * (_ + _))]

private lemma projPSD (v : Q2 → ℂ) : (proj v).PosSemidef :=
  posSemidef_vecMulVec_self_star v

private lemma shieldPSD (i : Fin 4) : (shieldState i).PosSemidef := by
  have h : (0 : ℂ) ≤ 1 / 2 := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)
  fin_cases i
  · exact ((projPSD (ket2 0 0)).add (projPSD (bell 2))).smul h
  · exact ((projPSD (ket2 1 1)).add (projPSD (bell 3))).smul h
  · exact projPSD chiPlus
  · exact projPSD chiMinus

private lemma rhoPSD (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : (rhoH p 0).PosSemidef := by
  simp only [rhoH, sub_zero, zero_div, Complex.ofReal_zero, Complex.ofReal_one, zero_smul,
    one_smul, add_zero]
  apply posSemidef_sum
  intro i _
  refine ((projPSD (bell i)).kronecker (shieldPSD i)).smul (Complex.zero_le_real.mpr ?_)
  have ha := div_nonneg h0 (by norm_num : (0 : ℝ) ≤ 2)
  have hb := div_nonneg (sub_nonneg.mpr h1) (by norm_num : (0 : ℝ) ≤ 2)
  fin_cases i
  · exact ha
  · exact ha
  · exact hb
  · exact hb

theorem solution :
    ptBob (rhoH (Real.sqrt 2 / (1 + Real.sqrt 2)) 0) = rhoH (Real.sqrt 2 / (1 + Real.sqrt 2)) 0 ∧
    (ptBob (rhoH (Real.sqrt 2 / (1 + Real.sqrt 2)) 0)).PosSemidef := by
  let p := Real.sqrt 2 / (1 + Real.sqrt 2)
  have hd : 0 < 1 + Real.sqrt 2 := by positivity
  have hp : (1 - p) * Real.sqrt 2 = p := by
    unfold p
    field_simp
    ring
  have he := invariant p (by exact_mod_cast hp)
  refine ⟨he, ?_⟩
  rw [he]
  exact rhoPSD p (by unfold p; positivity) ((div_le_one hd).mpr (by linarith))
