-- Prove2me | solution 1 for BoundEntPPT.exists_inseparable_output_of_distillable
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:57:39.353357+00:00
-- url     : https://prove2.me/submissions/32813359-3fde-4b6b-a209-705ff2c6167c

import Mathlib
import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability
import Definitions.hex_44.hex_2c.Def_BoundEntPPT_IsDistillable
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_f7.hex_17.Def_QAlgorithms_Papers_Independent_Information100_P04
open scoped Matrix ComplexOrder


namespace BoundEntPPT
open QAlgorithms.Papers.Independent.Information100.P04

lemma gamma_copies {A B : Type*} (X : Matrix (A × B) (A × B) ℂ) (n : ℕ) :
    gamma (copies X n) = copies (gamma X) n := rfl

lemma copies_psd {A B : Type*} [Fintype A] [Fintype B] (X : Matrix (A × B) (A × B) ℂ)
    (hX : X.PosSemidef) (n : ℕ) : (copies X n).PosSemidef := by
  induction n with
  | zero =>
    have : copies X 0 = 1 := by
      ext i j; simp [copies, Matrix.one_apply, Subsingleton.elim i j]
    rw [this]; exact Matrix.PosSemidef.one
  | succ n ih =>
    let e : ((Fin (n+1) → A) × (Fin (n+1) → B)) → (A × B) × ((Fin n → A) × (Fin n → B)) :=
      fun i => ((i.1 0, i.2 0), (Fin.tail i.1, Fin.tail i.2))
    have h := (hX.kronecker ih).submatrix e
    have heq : copies X (n+1) =
        (Matrix.kroneckerMap (fun x y : ℂ => x * y) X (copies X n)).submatrix e e := by
      ext i j
      simp [copies, Fin.prod_univ_succ, e, Matrix.kroneckerMap_apply, Fin.tail]
    rw [heq]; exact h

lemma gamma_sum {A B ι : Type*} [Fintype ι] (f : ι → Matrix (A × B) (A × B) ℂ) :
    gamma (∑ i, f i) = ∑ i, gamma (f i) := by
  ext i j; simp [gamma, Matrix.sum_apply]

lemma gamma_conj {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A : Matrix K I ℂ) (B : Matrix L J ℂ) (X : Matrix (I × J) (I × J) ℂ) :
    gamma (Matrix.kronecker A B * X * (Matrix.kronecker A B)ᴴ) =
      Matrix.kronecker A (B.map (starRingEnd ℂ)) * gamma X *
        (Matrix.kronecker A (B.map (starRingEnd ℂ)))ᴴ := by
  ext ⟨k, l⟩ ⟨k', l'⟩
  simp only [gamma, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.map_apply, Complex.star_def, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum, Matrix.kronecker]
  refine Finset.sum_congr rfl fun a' _ => ?_
  conv_lhs => rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun b' _ => ?_
  ring

theorem localOutput_ppt' {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] (ρ : Matrix (I × J) (I × J) ℂ)
    (hT : (gamma ρ).PosSemidef)
    (N : ℕ) {m : ℕ} (A : Fin m → Matrix K (Fin N → I) ℂ) (B : Fin m → Matrix L (Fin N → J) ℂ) :
    (gamma (localOutput ρ N A B)).PosSemidef := by
  unfold localOutput
  rw [gamma_sum]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  rw [gamma_conj, gamma_copies]
  exact (copies_psd _ hT N).mul_mul_conjTranspose_same _

lemma sing_entries : 
   (QAlgorithms.Papers.Independent.Dependency50.P42.singletState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
     Matrix.of fun p q => if p = q then (if p = (0,1) ∨ p = (1,0) then 1/2 else 0) else
       if (p = (0,1) ∧ q = (1,0)) ∨ (p = (1,0) ∧ q = (0,1)) then -1/2 else 0 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hc2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [QAlgorithms.Papers.Independent.Dependency50.P42.singletState,
    QAlgorithms.Papers.Independent.Dependency50.P42.singletVector, QAlgorithms.pureDensity,
    Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [Complex.conj_ofReal]
  all_goals (rw [hc2]; first | linear_combination (1/4 : ℂ) * hs | linear_combination (-1/4 : ℂ) * hs)

lemma fid_bound (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : (gamma σ).PosSemidef) :
    (QAlgorithms.Papers.Independent.Dependency50.P42.singletState * σ).trace.re ≤
      (1/2) * σ.trace.re := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hσ).2
    ((Pi.single ((0:Fin 2),(0:Fin 2)) (1:ℂ) + Pi.single ((1:Fin 2),(1:Fin 2)) (1:ℂ) : (Fin 2 × Fin 2) → ℂ))
  simp [dotProduct, Matrix.mulVec, gamma, Fintype.sum_prod_type, Fin.sum_univ_two,
    Pi.single_apply, mul_add, add_mul] at h
  rw [sing_entries]
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h' := (Complex.nonneg_iff.1 h).1
  simp at h'
  linarith

end BoundEntPPT

namespace BoundEntPPT
open QAlgorithms.Papers.Independent.Information100.P04

lemma sep_gamma_psd {I J : Type*} [Fintype I] [Fintype J] (X : Matrix (I × J) (I × J) ℂ)
    (h : QAlgorithms.Entanglement.IsSeparablePositive X) : (gamma X).PosSemidef := by
  obtain ⟨q, w, A, B, hw, hAB, rfl⟩ := h
  rw [gamma_sum]
  refine Matrix.posSemidef_sum _ fun j _ => ?_
  have : gamma ((w j : ℂ) • Matrix.kronecker (A j) (B j)) =
      (w j : ℂ) • Matrix.kroneckerMap (fun x y : ℂ => x * y) (A j) (B j)ᵀ := by
    ext p r; simp [gamma, Matrix.kroneckerMap_apply]
  rw [this]
  exact ((hAB j).1.1.kronecker (hAB j).2.1.transpose).smul (Complex.zero_le_real.2 (hw j))

end BoundEntPPT

open BoundEntPPT in
theorem solution {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (ρ : Matrix (I × J) (I × J) ℂ) (hD : BoundEntPPT.IsDistillable ρ) :
    ∃ N m : ℕ, ∃ A : Fin m → Matrix (Fin 2) (Fin N → I) ℂ,
      ∃ B : Fin m → Matrix (Fin 2) (Fin N → J) ℂ,
        ¬ QAlgorithms.Entanglement.IsSeparablePositive (BoundEntPPT.localOutput ρ N A B) := by
  obtain ⟨N, m, A, B, h0, h1⟩ := hD (1/4) (by norm_num)
  refine ⟨N, m, A, B, fun hs => ?_⟩
  have hb := BoundEntPPT.fid_bound _ (BoundEntPPT.sep_gamma_psd _ hs)
  linarith
