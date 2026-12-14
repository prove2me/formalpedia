-- Prove2me | solution 1 for QCloneFan.eq_52
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:02.575343+00:00
-- url     : https://prove2.me/submissions/f960ba89-b57b-481f-939e-57e3a091f060

import Mathlib
import Definitions.hex_53.hex_61.Def_QCloneFan_Machines

noncomputable section

open QCloneFan Matrix
open scoped ComplexConjugate

private def pairVec (ψ φ : Fin 2 → ℂ) (p : Fin 2 × Fin 2) : ℂ :=
  tens ψ φ p + tens φ ψ p

private def clones (ψ : Fin 2 → ℂ) :=
  QAlgorithms.traceRight (ketbra (bhOut ψ) (bhOut ψ))

private lemma bh_slice (ψ : Fin 2 → ℂ) (p : Fin 2 × Fin 2) (r : Fin 2) :
    bhOut ψ (p, r) = (Real.sqrt (1 / 6) : ℂ) * pairVec ψ (ket r) p := by
  have hs : Real.sqrt (2 / 3) = 2 * Real.sqrt (1 / 6) := by
    rw [show (2 / 3 : ℝ) = 2 ^ 2 * (1 / 6) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rcases p with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> fin_cases r <;>
    simp [bhOut, bhU0, bhU1, hs, pairVec, ket, tens] <;> ring

private lemma clones_entry (ψ : Fin 2 → ℂ) (p q : Fin 2 × Fin 2) :
    clones ψ p q = (1 / 6 : ℂ) *
      (pairVec ψ (ket 0) p * conj (pairVec ψ (ket 0) q) +
       pairVec ψ (ket 1) p * conj (pairVec ψ (ket 1) q)) := by
  have hs : (Real.sqrt (1 / 6) : ℂ) ^ 2 = 1 / 6 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [clones, QAlgorithms.traceRight, ketbra, of_apply, Fin.sum_univ_two,
    bh_slice, map_mul, Complex.conj_ofReal]
  rw [← hs]
  ring

private lemma pair_expand (ψ φ : Fin 2 → ℂ) (p : Fin 2 × Fin 2) :
    pairVec ψ φ p = φ 0 * pairVec ψ (ket 0) p + φ 1 * pairVec ψ (ket 1) p := by
  have h (i : Fin 2) : φ i = φ 0 * ket 0 i + φ 1 * ket 1 i := by
    fin_cases i <;> simp [ket]
  simp only [pairVec, tens]
  rw [h p.2, h p.1]
  ring

private lemma rotate_pair (a b x y z t : ℂ) (h : conj a * a + conj b * b = 1) :
    x * conj z + y * conj t =
      (a * x + b * y) * conj (a * z + b * t) +
      (conj b * x + -conj a * y) * conj (conj b * z + -conj a * t) := by
  calc
    _ = (conj a * a + conj b * b) * (x * conj z + y * conj t) := by rw [h, one_mul]
    _ = _ := by
      simp only [map_add, map_mul, map_neg, starRingEnd_self_apply]
      ring

private lemma clones_output (ψ : Fin 2 → ℂ) (hn : braket ψ ψ = 1) :
    clones ψ = (2 / 3 : ℂ) • ketbra (tens ψ ψ) (tens ψ ψ) +
      (1 / 6 : ℂ) • ketbra (pairVec ψ (perpQubit ψ)) (pairVec ψ (perpQubit ψ)) := by
  rw [braket, Fin.sum_univ_two] at hn
  ext p q
  rw [clones_entry, rotate_pair (ψ 0) (ψ 1) _ _ _ _ hn]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ketbra, of_apply]
  rw [← pair_expand ψ ψ p, ← pair_expand ψ ψ q,
    pair_expand ψ (perpQubit ψ) p, pair_expand ψ (perpQubit ψ) q]
  have hd (r) : pairVec ψ ψ r = tens ψ ψ r + tens ψ ψ r := rfl
  simp only [hd, perpQubit, cons_val_zero, cons_val_one, map_add]
  ring

private lemma clones_right (ψ : Fin 2 → ℂ) (hn : braket ψ ψ = 1) :
    QAlgorithms.traceRight (clones ψ) =
      (2 / 3 : ℂ) • ketbra ψ ψ + (1 / 6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [braket, Fin.sum_univ_two] at hn
  ext i j
  simp only [QAlgorithms.traceRight, of_apply, Fin.sum_univ_two, clones_entry]
  fin_cases i <;> fin_cases j <;>
    simp [pairVec, tens, ket, ketbra] <;>
    first | ring1 | linear_combination (1 / 6 : ℂ) * hn

private lemma clones_symmetric (ψ : Fin 2 → ℂ) :
    QAlgorithms.traceLeft (clones ψ) = QAlgorithms.traceRight (clones ψ) := by
  have swap (φ : Fin 2 → ℂ) (i j : Fin 2) :
      pairVec ψ φ (i,j) = pairVec ψ φ (j,i) := by
    simp only [pairVec, tens]
    ring
  ext i j
  simp only [QAlgorithms.traceLeft, QAlgorithms.traceRight, of_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [clones_entry, clones_entry, swap (ket 0) k i, swap (ket 0) k j,
    swap (ket 1) k i, swap (ket 1) k j]

private lemma braket_tens (x y z t : Fin 2 → ℂ) :
    braket (tens x y) (tens z t) = braket x z * braket y t := by
  simp only [braket, Fintype.sum_prod_type, tens, map_mul, Fin.sum_univ_two]
  ring

private lemma braket_pair (ψ : Fin 2 → ℂ) :
    braket (pairVec ψ (perpQubit ψ)) (tens ψ ψ) = 0 := by
  have ho : braket (perpQubit ψ) ψ = 0 := by
    simp [braket, perpQubit, Fin.sum_univ_two]
    ring
  have hadd (x y z : Fin 2 × Fin 2 → ℂ) :
      braket (fun i => x i + y i) z = braket x z + braket y z := by
    simp only [braket, map_add, add_mul, Finset.sum_add_distrib]
  unfold pairVec
  rw [hadd, braket_tens, braket_tens, ho, zero_mul, mul_zero, add_zero]

private lemma ketbra_action {ι : Type} [Fintype ι] (v x : ι → ℂ) :
    ketbra v v *ᵥ x = braket v x • v := by
  funext i
  simp only [mulVec, dotProduct, ketbra, of_apply, Pi.smul_apply, smul_eq_mul,
    braket, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma expect_eigen {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (x : ι → ℂ)
    (c : ℂ) (hn : braket x x = 1) (hm : M *ᵥ x = c • x) : expect M x = c := by
  rw [expect, hm]
  calc
    _ = c * braket x x := by
      simp only [braket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = c := by rw [hn, mul_one]

theorem solution (ψ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) :
    let ρout := QAlgorithms.traceRight (ketbra (bhOut ψ) (bhOut ψ))
    let ψψ := tens ψ ψ
    let w : Fin 2 × Fin 2 → ℂ := fun p => tens ψ (perpQubit ψ) p + tens (perpQubit ψ) ψ p
    ρout = (2 / 3 : ℂ) • ketbra ψψ ψψ + (1 / 6 : ℂ) • ketbra w w ∧
    QAlgorithms.traceRight ρout =
      (2 / 3 : ℂ) • ketbra ψ ψ + (1 / 6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    QAlgorithms.traceLeft ρout =
      (2 / 3 : ℂ) • ketbra ψ ψ + (1 / 6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    expect (QAlgorithms.traceRight ρout) ψ = 5 / 6 ∧
    expect ρout ψψ = 2 / 3 := by
  have hn : braket ψ ψ = 1 := by
    simp only [braket, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    rw [show ∑ i, ‖ψ i‖ ^ 2 = 1 from hψ, Complex.ofReal_one]
  have ht : braket (tens ψ ψ) (tens ψ ψ) = 1 := by rw [braket_tens, hn, one_mul]
  have ho := clones_output ψ hn
  have hr := clones_right ψ hn
  refine ⟨ho, hr, (clones_symmetric ψ).trans hr, ?_, ?_⟩
  · apply expect_eigen (QAlgorithms.traceRight (clones ψ)) ψ _ hn
    rw [hr, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, ketbra_action, hn,
      one_smul, ← add_smul, show (2 / 3 : ℂ) + 1 / 6 = 5 / 6 by norm_num]
  · apply expect_eigen (clones ψ) (tens ψ ψ) _ ht
    rw [ho, add_mulVec, smul_mulVec, smul_mulVec, ketbra_action, ketbra_action,
      ht, braket_pair, one_smul, zero_smul, smul_zero, add_zero]
