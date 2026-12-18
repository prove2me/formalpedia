-- Prove2me | solution 1 for ObfArbQC.lemma_3_15
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T07:25:00.271926+00:00
-- url     : https://prove2.me/submissions/7c7173d5-b94c-4f95-bfd8-90699ae90cbf

import Mathlib
import Definitions.hex_f3.hex_c3.Def_ObfArbQC_SPRU_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

open ObfArbQC
open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

namespace L315

/-- `A^{⊗2} P A^{†,⊗2}`. -/
def conjK (A : Op (Fin 2)) (P : Op (Fin 2 × Fin 2)) : Op (Fin 2 × Fin 2) :=
  (A ⊗ₖ A) * P * (A ⊗ₖ A)ᴴ

lemma conjK_mul (A B : Op (Fin 2)) (P : Op (Fin 2 × Fin 2)) :
    conjK (A * B) P = conjK A (conjK B P) := by
  unfold conjK
  rw [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The sign vector `i ↦ (-1)^{g i}`. -/
def sgn (g : Fin 2 → Fin 2) (i : Fin 2) : ℂ := if g i = 1 then -1 else 1

/-- The unnormalized Hadamard matrix. -/
def H0 : Op (Fin 2) := !![1, 1; 1, -1]

/-- `P' = (I + X ⊗ X)/2`. -/
def P1 : Op (Fin 2 × Fin 2) := fun p q => if (p.1 + p.2 : Fin 2) = q.1 + q.2 then 1 / 2 else 0

lemma conjK_smul (c : ℂ) (A : Op (Fin 2)) (P : Op (Fin 2 × Fin 2)) :
    conjK (c • A) P = (c * c * star c * star c) • conjK A P := by
  unfold conjK
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul]
  simp only [smul_smul, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  ring

lemma diag_piEq (g : Fin 2 → Fin 2) : conjK (Matrix.diagonal (sgn g)) (piEq 2) = piEq 2 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have h0 : g 0 = 0 ∨ g 0 = 1 := by omega
  have h1 : g 1 = 0 ∨ g 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
  simp [conjK, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, sgn, piEq, h0, h1,
    Matrix.diagonal_apply]

lemma diag_P1 (g : Fin 2 → Fin 2) : conjK (Matrix.diagonal (sgn g)) P1 = P1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have h0 : g 0 = 0 ∨ g 0 = 1 := by omega
  have h1 : g 1 = 0 ∨ g 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
  simp [conjK, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, sgn, P1, h0, h1,
    Matrix.diagonal_apply]

lemma H0_piEq : conjK H0 (piEq 2) = (4 : ℂ) • P1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
  simp [conjK, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, H0, piEq, P1] <;> norm_num

lemma H0_P1 : conjK H0 P1 = (4 : ℂ) • piEq 2 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
  simp [conjK, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, H0, piEq, P1] <;> norm_num


/-! ### The restriction for `n = 1`, `d = 2` -/

lemma bval_bits (i : Fin 2) : bval (bitsOfNat 1 (i : ℕ)) = (i : ℕ) := by
  fin_cases i <;> decide

def e2 : Fin 2 ≃ Bits 1 where
  toFun i := bitsOfNat 1 (i : ℕ)
  invFun x := if x 0 then 1 else 0
  left_inv i := by fin_cases i <;> decide
  right_inv x := by
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    cases h : x 0 <;> simp [h, bitsOfNat]

lemma resLow_eq (M : QOp 1) : resLow 2 M = M.submatrix e2 e2 := rfl

lemma resLow_mul (A B : QOp 1) : resLow 2 (A * B) = resLow 2 A * resLow 2 B := by
  rw [resLow_eq, resLow_eq, resLow_eq, Matrix.submatrix_mul_equiv]

lemma exp_half (k : ℕ) (hk : k < 2) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((2 : ℕ) : ℂ)) = if k = 1 then -1 else 1 := by
  interval_cases k
  · simp
  · simp only [Nat.cast_one, mul_one, if_true]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_pi_mul_I

lemma resLow_zPhase (g : Fin 2 → Fin 2) : resLow 2 (zPhase 1 2 g) = Matrix.diagonal (sgn g) := by
  rw [resLow_eq, zPhase, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext i
  simp only [Function.comp_apply]
  have hb : bval (e2 i) < 2 := by
    show bval (bitsOfNat 1 (i : ℕ)) < 2
    rw [bval_bits]; exact i.isLt
  rw [dif_pos hb]
  have hg : g ⟨bval (e2 i), hb⟩ = g i := by
    congr 1; ext; exact bval_bits i
  rw [hg, exp_half _ (g i).isLt, sgn]
  congr 1
  apply propext
  constructor
  · intro h; ext; simpa using h
  · intro h; rw [h]; rfl

/-- `1/√2` as a complex number. -/
def sq2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma resLow_hFourier : resLow 2 (hFourier 1 2) = sq2 • H0 := by
  rw [resLow_eq]
  ext i j
  simp only [Matrix.submatrix_apply, hFourier, Matrix.smul_apply, smul_eq_mul]
  have hi : bval (e2 i) = (i : ℕ) := bval_bits i
  have hj : bval (e2 j) = (j : ℕ) := bval_bits j
  rw [hi, hj, if_pos ⟨j.isLt, i.isLt⟩]
  fin_cases i <;> fin_cases j <;> simp [H0, sq2, div_eq_mul_inv]
  rw [show (2 : ℂ) * Real.pi * Complex.I * 2⁻¹ = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  ring


lemma sq2_star : star sq2 = sq2 := by
  simp [sq2]

lemma sq2_conj : (starRingEnd ℂ) sq2 = sq2 := sq2_star

lemma sq2_sq : sq2 * sq2 = 1 / 2 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  unfold sq2
  rw [← mul_inv, h2]
  norm_num

lemma sq2_four : sq2 * sq2 * star sq2 * star sq2 * 4 = 1 := by
  rw [sq2_star, show sq2 * sq2 * sq2 * sq2 * 4 = (sq2 * sq2) * (sq2 * sq2) * 4 by ring, sq2_sq]
  norm_num

lemma conjK_one (P : Op (Fin 2 × Fin 2)) : conjK 1 P = P := by
  simp [conjK]

lemma conjK_threeFold (f : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :
    conjK (resLow 2 (threeFold 1 2 f)) (piEq 2) = piEq 2 := by
  simp only [threeFold, resLow_mul, resLow_zPhase, resLow_hFourier, conjK_mul]
  simp only [diag_piEq, diag_P1, conjK_smul, H0_piEq, H0_P1, smul_smul, sq2_four, one_smul]

lemma conjK_toU (f : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :
    conjK (resLow 2 ((toU (threeFold 1 2 f) : UGrp (Bits 1)) : QOp 1)) (piEq 2) = piEq 2 := by
  unfold toU
  split_ifs with h
  · exact conjK_threeFold f
  · rw [resLow_eq]
    simp only [OneMemClass.coe_one, Matrix.submatrix_one_equiv]
    exact conjK_one _


/-! ### The `𝔇_3fold` twirl for `d = 2` is the identity on `Π^eq` -/

lemma T3_eq : twirlFwdRes 2 (D3fold 1 2) (piEq 2) = piEq 2 := by
  ext p q
  unfold twirlFwdRes D3fold
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp_rw [integral_dirac]
    have hf : ∀ f : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2),
        ((resLow 2 ((toU (threeFold 1 2 f) : UGrp (Bits 1)) : QOp 1) ⊗ₖ
            resLow 2 ((toU (threeFold 1 2 f) : UGrp (Bits 1)) : QOp 1)) * piEq 2 *
          (resLow 2 ((toU (threeFold 1 2 f) : UGrp (Bits 1)) : QOp 1) ⊗ₖ
            resLow 2 ((toU (threeFold 1 2 f) : UGrp (Bits 1)) : QOp 1))ᴴ) p q = piEq 2 p q := by
      intro f
      have := conjK_toU f
      unfold conjK at this
      rw [this]
    simp_rw [hf]
    rw [Finset.sum_const, Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [nsmul_eq_mul, Complex.real_smul]
    have hc : (Fintype.card ((Fin 2 → Fin 2) × (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · intro f _
    exact integrable_dirac (by simp)


/-! ### Norm facts -/

lemma norm_le_l2 {ι : Type*} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ≤ l2 v := by
  unfold l2
  rw [← Real.sqrt_sq (norm_nonneg (v i))]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i)

lemma l2_le_sum {ι : Type*} [Fintype ι] (v : ι → ℂ) : l2 v ≤ ∑ i, ‖v i‖ := by
  unfold l2
  rw [← Real.sqrt_sq (Finset.sum_nonneg (fun i _ => norm_nonneg (v i)))]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg (v i))

lemma bdd_opNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ) :
    BddAbove {r : ℝ | ∃ v : ι → ℂ, l2 v ≤ 1 ∧ r = l2 (A *ᵥ v)} := by
  refine ⟨∑ i, ∑ j, ‖A i j‖, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  refine (l2_le_sum _).trans (Finset.sum_le_sum fun i _ => ?_)
  calc ‖(A *ᵥ v) i‖ = ‖∑ j, A i j * v j‖ := rfl
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖A i j‖ := by
      apply Finset.sum_le_sum; intro j _
      rw [norm_mul]
      have h1 := (norm_le_l2 v j).trans hv
      calc ‖A i j‖ * ‖v j‖ ≤ ‖A i j‖ * 1 := by gcongr
        _ = ‖A i j‖ := mul_one _

lemma l2_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ) (v : ι → ℂ)
    (hv : l2 v ≤ 1) : l2 (A *ᵥ v) ≤ opNorm A :=
  le_csSup (bdd_opNorm A) ⟨v, hv, rfl⟩

lemma cs {ι : Type*} [Fintype ι] (w y : ι → ℂ) : ‖∑ i, star (w i) * y i‖ ≤ l2 w * l2 y := by
  calc ‖∑ i, star (w i) * y i‖ ≤ ∑ i, ‖w i‖ * ‖y i‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        congr 1; ext i; rw [norm_mul, norm_star]
    _ ≤ l2 w * l2 y := by
        unfold l2
        rw [← Real.sqrt_mul (Finset.sum_nonneg (fun i _ => by positivity))]
        refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _


/-! ### Invariance of the Haar twirl under `H ⊗ H` -/

/-- `F(C) = C^{⊗2} Π^eq C^{†,⊗2}`. -/
def FH (C : UGrp (Fin 2)) : Op (Fin 2 × Fin 2) := conjK (C : Op (Fin 2)) (piEq 2)

lemma entry_cont (i j : Fin 2) : Continuous (fun C : UGrp (Fin 2) => (C : Op (Fin 2)) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

lemma FH_cont (p q : Fin 2 × Fin 2) : Continuous (fun C : UGrp (Fin 2) => FH C p q) := by
  unfold FH conjK
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  refine continuous_finsetSum _ (fun r _ => ?_)
  refine Continuous.mul (continuous_finsetSum _ (fun s _ => ?_)) ?_
  · exact ((entry_cont _ _).mul (entry_cont _ _)).mul continuous_const
  · exact continuous_star.comp ((entry_cont _ _).mul (entry_cont _ _))

lemma FH_int (p q : Fin 2 × Fin 2) :
    Integrable (fun C : UGrp (Fin 2) => FH C p q) (haarU (Fin 2)) :=
  (FH_cont p q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma V_mem : sq2 • H0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h := sq2_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H0, Matrix.mul_apply, Fin.sum_univ_two, sq2_conj, Matrix.star_apply] <;>
    linear_combination (2 : ℂ) * h

/-- The Hadamard gate as an element of `U(2)`. -/
def V : UGrp (Fin 2) := ⟨sq2 • H0, V_mem⟩

lemma FH_mul (C : UGrp (Fin 2)) : FH (V * C) = conjK (sq2 • H0) (FH C) := by
  unfold FH
  rw [show ((V * C : UGrp (Fin 2)) : Op (Fin 2)) = (sq2 • H0) * (C : Op (Fin 2)) from rfl,
    conjK_mul]

lemma conjK_apply (A : Op (Fin 2)) (P : Op (Fin 2 × Fin 2)) (x y : Fin 2 × Fin 2) :
    conjK A P x y = ∑ p, ∑ q, (A ⊗ₖ A) x p * P p q * star ((A ⊗ₖ A) y q) := by
  unfold conjK
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The vector `k = ⟨0,1| (H ⊗ H)`. -/
def kv (p : Fin 2 × Fin 2) : ℂ := ((sq2 • H0) ⊗ₖ (sq2 • H0)) ((0 : Fin 2), (1 : Fin 2)) p

lemma TH_inv : twirlFwd (haarU (Fin 2)) (piEq 2) ((0 : Fin 2), (1 : Fin 2)) ((0 : Fin 2), (1 : Fin 2)) =
    ∑ p, ∑ q, kv p * twirlFwd (haarU (Fin 2)) (piEq 2) p q * star (kv q) := by
  have : (haarU (Fin 2)).IsMulLeftInvariant := by unfold haarU; infer_instance
  have h1 := integral_mul_left_eq_self (μ := haarU (Fin 2))
    (fun C : UGrp (Fin 2) => FH C ((0 : Fin 2), (1 : Fin 2)) ((0 : Fin 2), (1 : Fin 2))) V
  show ∫ C, FH C ((0 : Fin 2), (1 : Fin 2)) ((0 : Fin 2), (1 : Fin 2)) ∂(haarU (Fin 2)) =
    ∑ p, ∑ q, kv p * (∫ C, FH C p q ∂(haarU (Fin 2))) * star (kv q)
  rw [← h1]
  simp_rw [FH_mul, conjK_apply]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ =>
    ((FH_int p q).const_mul _).mul_const _))]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [integral_finsetSum _ (fun q _ => ((FH_int p q).const_mul _).mul_const _)]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [integral_mul_const, integral_const_mul]
  rfl


lemma kv_val (a b : Fin 2) : kv (a, b) = (1 / 2 : ℂ) * (if b = 1 then -1 else 1) := by
  have h := sq2_sq
  fin_cases a <;> fin_cases b <;> simp [kv, H0, Matrix.kroneckerMap_apply] <;>
    linear_combination h

lemma l2_ket01 : l2 (ket ((0 : Fin 2), (1 : Fin 2))) = 1 := by
  simp [l2, ket, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma l2_kv : l2 (fun p => star (kv p)) = 1 := by
  have hn : ∀ p : Fin 2 × Fin 2, ‖star (kv p)‖ ^ 2 = 1 / 4 := by
    rintro ⟨a, b⟩
    rw [norm_star, kv_val]
    split_ifs <;> norm_num
  unfold l2
  simp only [hn, Finset.sum_const, Finset.card_univ]
  norm_num

lemma S1_val : ∑ p, ∑ q, kv p * piEq 2 p q * star (kv q) = 1 / 2 := by
  simp [piEq, kv_val, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
  norm_num

end L315

open L315 in
theorem solution : ¬ (∀ (n d : ℕ), 1 ≤ d → d ≤ 2 ^ n →
    IsSPresApproxRestricted2Design n d (D3fold n d) (piEq d) (1 / ((d : ℝ) * ((d : ℝ) + 1)))) := by
  intro h
  have hb := (h 1 2 (by norm_num) (by norm_num)).2.1
  rw [T3_eq] at hb
  have hb' : opNorm (piEq 2 - twirlFwd (haarU (Fin 2)) (piEq 2)) ≤ 1 / 6 := by
    refine hb.trans (le_of_eq ?_); norm_num
  set TH := twirlFwd (haarU (Fin 2)) (piEq 2) with hTH
  set t := TH ((0 : Fin 2), (1 : Fin 2)) ((0 : Fin 2), (1 : Fin 2)) with ht
  -- the `(01, 01)` entry of the difference is `-t`
  have ha : ‖t‖ ≤ 1 / 6 := by
    have h1 := l2_mulVec_le (piEq 2 - TH) _ (le_of_eq l2_ket01)
    have h2 := norm_le_l2 ((piEq 2 - TH) *ᵥ ket ((0 : Fin 2), (1 : Fin 2)))
      ((0 : Fin 2), (1 : Fin 2))
    have h3 : ((piEq 2 - TH) *ᵥ ket ((0 : Fin 2), (1 : Fin 2))) ((0 : Fin 2), (1 : Fin 2)) = -t := by
      simp [Matrix.mulVec, dotProduct, ket, piEq, Matrix.sub_apply, ht]
    rw [h3, norm_neg] at h2
    linarith
  -- the difference tested against `k = ⟨01| (H ⊗ H)` is `1/2 - t`, by invariance of the Haar twirl
  have hXh : ∑ p, star (star (kv p)) * ((piEq 2 - TH) *ᵥ (fun p => star (kv p))) p = 1 / 2 - t := by
    have hinv : t = ∑ p, ∑ q, kv p * TH p q * star (kv q) := TH_inv
    rw [hinv, ← S1_val, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.sum_sub_distrib]
    simp only [star_star, Matrix.mulVec, dotProduct, Matrix.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  have hcs := cs (fun p => star (kv p)) ((piEq 2 - TH) *ᵥ (fun p => star (kv p)))
  rw [hXh, l2_kv, one_mul] at hcs
  have hXv := l2_mulVec_le (piEq 2 - TH) (fun p => star (kv p)) (le_of_eq l2_kv)
  have hc : ‖(1 / 2 : ℂ) - t‖ ≤ 1 / 6 := hcs.trans (hXv.trans hb')
  have hfin : ‖(1 / 2 : ℂ)‖ ≤ 1 / 3 := by
    calc ‖(1 / 2 : ℂ)‖ = ‖((1 / 2 : ℂ) - t) + t‖ := by ring_nf
      _ ≤ ‖(1 / 2 : ℂ) - t‖ + ‖t‖ := norm_add_le _ _
      _ ≤ 1 / 3 := by linarith
  norm_num at hfin
