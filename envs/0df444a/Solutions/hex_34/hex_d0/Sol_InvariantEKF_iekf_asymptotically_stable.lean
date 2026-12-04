-- Prove2me | solution 1 for InvariantEKF.iekf_asymptotically_stable
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T19:19:06.04929+00:00
-- url     : https://prove2.me/submissions/ccdc1995-d310-4aad-a582-757edeff7f1e

import Mathlib
import Definitions.hex_68.hex_7e.Def_InvariantEKF_Basic
import Theorems.hex_d0.hex_7a.Thm_InvariantEKF_log_linear_property
import Theorems.hex_c0.hex_5b.Thm_InvariantEKF_lie_chart_bch_update
import Theorems.hex_c0.hex_06.Thm_InvariantEKF_riccati_finite_horizon_bounds
import Theorems.hex_3a.hex_96.Thm_InvariantEKF_kalman_block_lyapunov_contraction

open MeasureTheory Matrix Filter Topology

noncomputable section

namespace MainIEKFProof

open InvariantEKF

/-! ### Minimal Matrix, Norm, ODE Uniqueness, and Segment Propagation Helpers -/

def eucNormSq {d : ℕ} (x : Fin d → ℝ) : ℝ := x ⬝ᵥ x
def eucNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := Real.sqrt (eucNormSq x)

lemma eucNormSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ eucNormSq x := by
  unfold eucNormSq dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma eucNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ eucNorm x := Real.sqrt_nonneg _
lemma eucNorm_sq {d : ℕ} (x : Fin d → ℝ) : (eucNorm x) ^ 2 = eucNormSq x := Real.sq_sqrt (eucNormSq_nonneg x)

lemma norm_le_eucNorm {d : ℕ} (x : Fin d → ℝ) : ‖x‖ ≤ eucNorm x := by
  rw [pi_norm_le_iff_of_nonneg (eucNorm_nonneg x)]
  intro i; rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  calc (x i) ^ 2 = x i * x i := sq (x i)
    _ ≤ ∑ j : Fin d, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)

lemma eucNormSq_le_card_mul_norm_sq {d : ℕ} (x : Fin d → ℝ) :
    eucNormSq x ≤ (d : ℝ) * ‖x‖ ^ 2 := by
  unfold eucNormSq dotProduct
  calc ∑ i : Fin d, x i * x i
      ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have hi : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
        rw [← sq]; nlinarith [sq_abs (x i), abs_nonneg (x i)]
    _ = (d : ℝ) * ‖x‖ ^ 2 := by simp

lemma eucNorm_le_sqrt_card_mul_norm {d : ℕ} (x : Fin d → ℝ) :
    eucNorm x ≤ Real.sqrt d * ‖x‖ := by
  unfold eucNorm
  calc Real.sqrt (eucNormSq x) ≤ Real.sqrt ((d : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt (eucNormSq_le_card_mul_norm_sq x)
    _ = Real.sqrt d * ‖x‖ := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg x)]

lemma frob_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : 0 ≤ frob A := Real.sqrt_nonneg _
lemma frob_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (frob A) ^ 2 = ∑ i, ∑ j, A i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma frob_eq_zero {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} : frob A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : ∑ i, ∑ j, A i j ^ 2 = 0 := by rw [← frob_sq, h]; ring
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
      Finset.sum_nonneg fun j' _ => sq_nonneg (A i' j')).mp hsq i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg (A i j')).mp hi j (Finset.mem_univ j))
  · rintro rfl; simp [frob]

lemma mulVec_eucNormSq_le_frob_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (frob A) ^ 2 * (x ⬝ᵥ x) := by
  rw [frob_sq]; unfold dotProduct
  calc ∑ i : m, (A *ᵥ x) i * (A *ᵥ x) i
      = ∑ i : m, (∑ j : n, A i j * x j) ^ 2 := by congr 1; ext i; simp [mulVec, dotProduct, sq]
    _ ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * (∑ j : n, x j * x j) := Finset.sum_le_sum fun i _ => by
        simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun j => A i j) x
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * ∑ j : n, x j * x j := by rw [← Finset.sum_mul]

lemma isHermitian_iff_transpose_eq {m : Type*} {A : Matrix m m ℝ} : A.IsHermitian ↔ Aᵀ = A := by
  simp [IsHermitian, conjTranspose]
  constructor <;> intro h <;> ext i j <;> simpa using congr_fun (congr_fun h i) j

lemma posSemidef_iff_real {m : Type*} [Fintype m] {A : Matrix m m ℝ} :
    A.PosSemidef ↔ Aᵀ = A ∧ ∀ x : m → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, isHermitian_iff_transpose_eq]; simp [star_trivial]

lemma posDef_iff_real {m : Type*} [Fintype m] {A : Matrix m m ℝ} :
    A.PosDef ↔ Aᵀ = A ∧ ∀ x : m → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, isHermitian_iff_transpose_eq]; simp [star_trivial]

lemma posDef_posSemidef {m : Type*} [Fintype m] {A : Matrix m m ℝ} (hA : A.PosDef) : A.PosSemidef := by
  rw [posSemidef_iff_real]; rw [posDef_iff_real] at hA
  exact ⟨hA.1, fun x => if hx : x = 0 then by simp [hx] else le_of_lt (hA.2 x hx)⟩

lemma loewnerLE_iff {m : Type*} [Fintype m] {A B : Matrix m m ℝ} :
    LoewnerLE A B ↔ (B - A)ᵀ = B - A ∧ ∀ x : m → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  rw [LoewnerLE, posSemidef_iff_real]
  constructor
  · rintro ⟨hT, hq⟩; refine ⟨hT, fun x => ?_⟩; have hx := hq x; rw [sub_mulVec, dotProduct_sub] at hx; linarith
  · rintro ⟨hT, hq⟩; refine ⟨hT, fun x => ?_⟩; rw [sub_mulVec, dotProduct_sub]; linarith [hq x]

lemma loewnerLE_trans {m : Type*} [Fintype m] {A B C : Matrix m m ℝ}
    (h1 : LoewnerLE A B) (h2 : LoewnerLE B C) : LoewnerLE A C := by
  rw [loewnerLE_iff] at h1 h2 ⊢
  have hca : C - A = (C - B) + (B - A) := by abel
  exact ⟨by rw [hca, transpose_add, h2.1, h1.1], fun x => le_trans (h1.2 x) (h2.2 x)⟩

lemma loewnerLE_smul {m : Type*} [Fintype m] {A B : Matrix m m ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : LoewnerLE A B) : LoewnerLE (c • A) (c • B) := by
  rw [loewnerLE_iff] at h ⊢
  exact ⟨by rw [← smul_sub, transpose_smul, h.1],
    fun x => by simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h.2 x) hc⟩

lemma quad_conj {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℝ) (M : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * A * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (A *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec]

lemma loewnerLE_conj' {m n : Type*} [Fintype m] [Fintype n] {A B : Matrix m m ℝ}
    (h : LoewnerLE A B) (M : Matrix n m ℝ) : LoewnerLE (M * A * Mᵀ) (M * B * Mᵀ) := by
  rw [loewnerLE_iff] at h ⊢
  refine ⟨?_, fun x => ?_⟩
  · have : M * B * Mᵀ - M * A * Mᵀ = M * (B - A) * Mᵀ := by simp [Matrix.mul_sub, Matrix.sub_mul]
    rw [this, transpose_mul, transpose_mul, transpose_transpose, h.1, Matrix.mul_assoc]
  · have hA := quad_conj A Mᵀ x
    have hB := quad_conj B Mᵀ x
    rw [transpose_transpose] at hA hB
    rw [hA, hB]; exact h.2 (Mᵀ *ᵥ x)

lemma posDef_of_loewnerLE_smul_one {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    {c : ℝ} (hc : 0 < c) (h : LoewnerLE (c • (1 : Matrix m m ℝ)) A) : A.PosDef := by
  rw [loewnerLE_iff] at h; rw [posDef_iff_real]
  refine ⟨?_, fun x hx => ?_⟩
  · have hT := h.1; simp only [transpose_sub, transpose_smul, transpose_one] at hT
    calc Aᵀ = (Aᵀ - c • 1) + c • 1 := by abel
      _ = (A - c • 1) + c • 1 := by rw [hT]
      _ = A := by abel
  · have hq := h.2 x; simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hq
    have hpos : 0 < x ⬝ᵥ x := by
      have : ∃ i, x i ≠ 0 := by by_contra hall; push Not at hall; exact hx (funext hall)
      obtain ⟨i, hi⟩ := this
      calc 0 < x i * x i := mul_self_pos.mpr hi
        _ ≤ ∑ j : m, x j * x j := Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    linarith [mul_pos hc hpos]

lemma posDef_isUnit_det {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} (hA : A.PosDef) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := (posDef_iff_real.mp hA).2 v hv_ne; rw [hv, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

lemma posDef_inv {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} (hA : A.PosDef) : A⁻¹.PosDef := by
  have hu := posDef_isUnit_det hA; rw [posDef_iff_real]
  refine ⟨by rw [transpose_nonsing_inv, (posDef_iff_real.mp hA).1], fun x hx => ?_⟩
  have hAx : A⁻¹ *ᵥ x ≠ 0 := by
    intro h0; apply hx
    calc x = (A * A⁻¹) *ᵥ x := by rw [mul_nonsing_inv _ hu, one_mulVec]
      _ = A *ᵥ (A⁻¹ *ᵥ x) := by rw [mulVec_mulVec]
      _ = 0 := by rw [h0, mulVec_zero]
  have hpos := (posDef_iff_real.mp hA).2 (A⁻¹ *ᵥ x) hAx
  have heq : (A⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ x)) = x ⬝ᵥ (A⁻¹ *ᵥ x) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, dotProduct_comm]
  linarith

lemma dotProduct_symm_mulVec {m : Type*} [Fintype m] {A : Matrix m m ℝ} (hA : Aᵀ = A) (x y : m → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, hA, dotProduct_comm]

lemma loewnerLE_inv_anti {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hle : LoewnerLE A B) : LoewnerLE B⁻¹ A⁻¹ := by
  have huA := posDef_isUnit_det hA; have huB := posDef_isUnit_det hB
  have hsymA := (posDef_iff_real.mp hA).1
  rw [loewnerLE_iff]
  refine ⟨by rw [transpose_sub, (posDef_iff_real.mp (posDef_inv hA)).1,
      (posDef_iff_real.mp (posDef_inv hB)).1], fun x => ?_⟩
  set z := B⁻¹ *ᵥ x; set w := A⁻¹ *ᵥ x - z
  have hBz : B *ᵥ z = x := by rw [mulVec_mulVec, mul_nonsing_inv _ huB, one_mulVec]
  have h1 : 0 ≤ w ⬝ᵥ (A *ᵥ w) := (posSemidef_iff_real.mp (posDef_posSemidef hA)).2 w
  have h2 : 0 ≤ z ⬝ᵥ ((B - A) *ᵥ z) := (posSemidef_iff_real.mp hle).2 z
  have hAw : A *ᵥ w = x - A *ᵥ z := by
    simp only [w, mulVec_sub, mulVec_mulVec, mul_nonsing_inv _ huA, one_mulVec]
  have hdot : (A⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ z) = x ⬝ᵥ z := by
    rw [dotProduct_symm_mulVec hsymA (A⁻¹ *ᵥ x) z, mulVec_mulVec, mul_nonsing_inv _ huA,
      one_mulVec, dotProduct_comm]
  have hdiff : w ⬝ᵥ (A *ᵥ w) + z ⬝ᵥ ((B - A) *ᵥ z) = x ⬝ᵥ (A⁻¹ *ᵥ x) - x ⬝ᵥ z := by
    rw [hAw, sub_mulVec, dotProduct_sub, hBz, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      hdot, dotProduct_comm (A⁻¹ *ᵥ x) x, dotProduct_comm z x]; ring
  linarith

lemma loewnerLE_inv_smul_one {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} {c : ℝ}
    (hc : 0 < c) (hA : A.PosDef) (hle : LoewnerLE (c • (1 : Matrix m m ℝ)) A) :
    LoewnerLE A⁻¹ (c⁻¹ • (1 : Matrix m m ℝ)) := by
  have hc1 : (c • (1 : Matrix m m ℝ)).PosDef :=
    posDef_of_loewnerLE_smul_one hc (by rw [loewnerLE_iff]; exact ⟨by simp, fun _ => le_rfl⟩)
  have hinv := loewnerLE_inv_anti hc1 hA hle
  have hsmul : (c • (1 : Matrix m m ℝ))⁻¹ = c⁻¹ • (1 : Matrix m m ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm, mul_inv_cancel₀ (ne_of_gt hc), one_smul, mul_one]
  rwa [hsmul] at hinv

lemma loewnerLE_smul_one_inv {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} {c : ℝ}
    (hc : 0 < c) (hA : A.PosDef) (hle : LoewnerLE A (c • (1 : Matrix m m ℝ))) :
    LoewnerLE (c⁻¹ • (1 : Matrix m m ℝ)) A⁻¹ := by
  have hc1 : (c • (1 : Matrix m m ℝ)).PosDef :=
    posDef_of_loewnerLE_smul_one hc (by rw [loewnerLE_iff]; exact ⟨by simp, fun _ => le_rfl⟩)
  have hinv := loewnerLE_inv_anti hA hc1 hle
  have hsmul : (c • (1 : Matrix m m ℝ))⁻¹ = c⁻¹ • (1 : Matrix m m ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm, mul_inv_cancel₀ (ne_of_gt hc), one_smul, mul_one]
  rwa [hsmul] at hinv

lemma posSemidef_cauchy_schwarz {m : Type*} [Fintype m] {M : Matrix m m ℝ} (hM : M.PosSemidef)
    (x y : m → ℝ) :
    (x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) := by
  have hsym := (posSemidef_iff_real.mp hM).1; have hq := (posSemidef_iff_real.mp hM).2
  by_cases hy : y ⬝ᵥ (M *ᵥ y) = 0
  · have hxy : x ⬝ᵥ (M *ᵥ y) = 0 := by
      by_contra hne
      set t : ℝ := -(x ⬝ᵥ (M *ᵥ x) + 1) / (2 * (x ⬝ᵥ (M *ᵥ y)))
      have hpos := hq (x + t • y)
      have hexp : (x + t • y) ⬝ᵥ (M *ᵥ (x + t • y)) =
          x ⬝ᵥ (M *ᵥ x) + 2 * t * (x ⬝ᵥ (M *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (M *ᵥ y)) := by
        rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          dotProduct_symm_mulVec hsym y x]; simp only [smul_eq_mul]; ring
      rw [hexp, hy, mul_zero, add_zero] at hpos
      have hcalc : 2 * t * (x ⬝ᵥ (M *ᵥ y)) = -(x ⬝ᵥ (M *ᵥ x) + 1) := by dsimp [t]; field_simp
      linarith
    rw [hxy, hy]; ring_nf; exact le_rfl
  · have hy_pos : 0 < y ⬝ᵥ (M *ᵥ y) := lt_of_le_of_ne (hq y) (Ne.symm hy)
    set t : ℝ := -(x ⬝ᵥ (M *ᵥ y)) / (y ⬝ᵥ (M *ᵥ y))
    have hpos := hq (x + t • y)
    have hexp : (x + t • y) ⬝ᵥ (M *ᵥ (x + t • y)) =
        x ⬝ᵥ (M *ᵥ x) + 2 * t * (x ⬝ᵥ (M *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (M *ᵥ y)) := by
      rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        dotProduct_symm_mulVec hsym y x]; simp only [smul_eq_mul]; ring
    rw [hexp] at hpos
    have hcalc : (x ⬝ᵥ (M *ᵥ x) + 2 * t * (x ⬝ᵥ (M *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (M *ᵥ y))) *
        (y ⬝ᵥ (M *ᵥ y)) = (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) - (x ⬝ᵥ (M *ᵥ y)) ^ 2 := by
      dsimp [t]; field_simp; ring
    have hmul := mul_nonneg hpos (le_of_lt hy_pos); linarith

lemma quad_sqrt_add_le {m : Type*} [Fintype m] {M : Matrix m m ℝ} (hM : M.PosSemidef) (x y : m → ℝ) :
    Real.sqrt ((x + y) ⬝ᵥ (M *ᵥ (x + y))) ≤
      Real.sqrt (x ⬝ᵥ (M *ᵥ x)) + Real.sqrt (y ⬝ᵥ (M *ᵥ y)) := by
  have hsym := (posSemidef_iff_real.mp hM).1; have hq := (posSemidef_iff_real.mp hM).2
  have hcs := posSemidef_cauchy_schwarz hM x y
  have hxy_le : x ⬝ᵥ (M *ᵥ y) ≤ Real.sqrt (x ⬝ᵥ (M *ᵥ x)) * Real.sqrt (y ⬝ᵥ (M *ᵥ y)) := by
    calc x ⬝ᵥ (M *ᵥ y) ≤ |x ⬝ᵥ (M *ᵥ y)| := le_abs_self _
      _ = Real.sqrt ((x ⬝ᵥ (M *ᵥ y)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y))) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (x ⬝ᵥ (M *ᵥ x)) * Real.sqrt (y ⬝ᵥ (M *ᵥ y)) := Real.sqrt_mul (hq x) _
  have hsq : (Real.sqrt ((x + y) ⬝ᵥ (M *ᵥ (x + y)))) ^ 2 ≤
      (Real.sqrt (x ⬝ᵥ (M *ᵥ x)) + Real.sqrt (y ⬝ᵥ (M *ᵥ y))) ^ 2 := by
    rw [Real.sq_sqrt (hq (x + y)), add_sq, Real.sq_sqrt (hq x), Real.sq_sqrt (hq y)]
    have hexp : (x + y) ⬝ᵥ (M *ᵥ (x + y)) = x ⬝ᵥ (M *ᵥ x) + 2 * (x ⬝ᵥ (M *ᵥ y)) + y ⬝ᵥ (M *ᵥ y) := by
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_symm_mulVec hsym y x]; ring
    linarith
  nlinarith [Real.sqrt_nonneg ((x + y) ⬝ᵥ (M *ᵥ (x + y))),
    Real.sqrt_nonneg (x ⬝ᵥ (M *ᵥ x)), Real.sqrt_nonneg (y ⬝ᵥ (M *ᵥ y))]

lemma posSemidef_mulVec_sq_le {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} {C : ℝ}
    (hA : A.PosSemidef) (hC : 0 ≤ C) (hle : LoewnerLE A (C • (1 : Matrix m m ℝ))) (v : m → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ C ^ 2 * (v ⬝ᵥ v) := by
  have hcs := posSemidef_cauchy_schwarz hA (A *ᵥ v) v
  have h1 : (A *ᵥ v) ⬝ᵥ (A *ᵥ (A *ᵥ v)) ≤ C * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
    simpa [smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hle).2 (A *ᵥ v)
  have h2 : v ⬝ᵥ (A *ᵥ v) ≤ C * (v ⬝ᵥ v) := by
    simpa [smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hle).2 v
  have hnn : 0 ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hqnn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := (posSemidef_iff_real.mp hA).2 v
  have hfirst : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ C * (v ⬝ᵥ (A *ᵥ v)) := by
    by_cases h0 : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0
    · rw [h0]; exact mul_nonneg hC hqnn
    · have hpos : 0 < (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := lt_of_le_of_ne hnn (Ne.symm h0)
      have := mul_le_mul_of_nonneg_right h1 hqnn; nlinarith
  calc _ ≤ C * (v ⬝ᵥ (A *ᵥ v)) := hfirst
    _ ≤ C * (C * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left h2 hC
    _ = C ^ 2 * (v ⬝ᵥ v) := by ring

/-- Uniform Frobenius norm bound on the Kalman gain `L = P Hᵀ (H P Hᵀ + N)⁻¹`. -/
lemma frob_kalmanGain_le {d K N : ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) {γmax : ℝ} (hγmax : 0 < γmax)
    (hP_hi : LoewnerLE P (γmax • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (H : Matrix (Fin K × Fin N) (Fin d) ℝ)
    {Nn : Matrix (Fin K × Fin N) (Fin K × Fin N) ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hN_lo : LoewnerLE (δ • (1 : Matrix (Fin K × Fin N) (Fin K × Fin N) ℝ)) Nn) :
    frob (kalmanGain P H Nn) ≤ Real.sqrt ((K * N : ℕ) : ℝ) * γmax * frob H / δ := by
  set S := H * P * Hᵀ + Nn
  have hHPH : (H * P * Hᵀ).PosSemidef := by
    have h0 : LoewnerLE (0 : Matrix (Fin d) (Fin d) ℝ) P := by simpa [LoewnerLE] using posDef_posSemidef hP
    simpa [LoewnerLE] using loewnerLE_conj' h0 H
  have hS_lo : LoewnerLE (δ • (1 : Matrix (Fin K × Fin N) (Fin K × Fin N) ℝ)) S :=
    loewnerLE_trans hN_lo (by rw [LoewnerLE]; dsimp [S]; rw [add_sub_cancel_right]; exact hHPH)
  have hS_pd : S.PosDef := posDef_of_loewnerLE_smul_one hδ hS_lo
  have hSinv_hi : LoewnerLE S⁻¹ (δ⁻¹ • (1 : Matrix (Fin K × Fin N) (Fin K × Fin N) ℝ)) :=
    loewnerLE_inv_smul_one hδ hS_pd hS_lo
  have hfT : frob Hᵀ = frob H := by unfold frob; congr 1; rw [Finset.sum_comm]; rfl
  have hsq : (frob (kalmanGain P H Nn)) ^ 2 ≤ (Real.sqrt ((K * N : ℕ) : ℝ) * γmax * frob H / δ) ^ 2 := by
    rw [frob_sq, Finset.sum_comm]
    have hcol : ∀ p : Fin K × Fin N,
        ∑ i : Fin d, (kalmanGain P H Nn i p) ^ 2 ≤ (γmax * frob H / δ) ^ 2 := by
      intro p
      set ep : Fin K × Fin N → ℝ := Pi.single p 1
      have hcol_eq : ∑ i : Fin d, (kalmanGain P H Nn i p) ^ 2 =
          (kalmanGain P H Nn *ᵥ ep) ⬝ᵥ (kalmanGain P H Nn *ᵥ ep) := by
        unfold dotProduct mulVec; congr 1; ext i; simp [ep, Pi.single_apply, sq]
      rw [hcol_eq]
      have hLeq : kalmanGain P H Nn *ᵥ ep = P *ᵥ (Hᵀ *ᵥ (S⁻¹ *ᵥ ep)) := by
        simp only [kalmanGain, S, Matrix.mul_assoc, mulVec_mulVec]
      rw [hLeq]
      have h1 := posSemidef_mulVec_sq_le (posDef_posSemidef hP) (le_of_lt hγmax) hP_hi (Hᵀ *ᵥ (S⁻¹ *ᵥ ep))
      have h2 := mulVec_eucNormSq_le_frob_sq Hᵀ (S⁻¹ *ᵥ ep); rw [hfT] at h2
      have h3 := posSemidef_mulVec_sq_le (posDef_posSemidef (posDef_inv hS_pd))
        (inv_nonneg.mpr (le_of_lt hδ)) hSinv_hi ep
      have hep : ep ⬝ᵥ ep = 1 := by simp [ep, dotProduct, Pi.single_apply]
      rw [hep, mul_one] at h3
      calc _ ≤ γmax ^ 2 * ((frob H) ^ 2 * (δ⁻¹) ^ 2) :=
            le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))) (sq_nonneg _))
        _ = (γmax * frob H / δ) ^ 2 := by rw [div_eq_mul_inv]; ring
    calc ∑ p : Fin K × Fin N, ∑ i : Fin d, (kalmanGain P H Nn i p) ^ 2
        ≤ ∑ _p : Fin K × Fin N, (γmax * frob H / δ) ^ 2 := Finset.sum_le_sum fun p _ => hcol p
      _ = ((K * N : ℕ) : ℝ) * (γmax * frob H / δ) ^ 2 := by simp [Fintype.card_prod]
      _ = (Real.sqrt ((K * N : ℕ) : ℝ) * γmax * frob H / δ) ^ 2 := by
          rw [mul_div_assoc, mul_div_assoc, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  rw [← Real.sqrt_sq (frob_nonneg _)]
  calc Real.sqrt ((frob (kalmanGain P H Nn)) ^ 2)
      ≤ Real.sqrt ((Real.sqrt ((K * N : ℕ) : ℝ) * γmax * frob H / δ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((K * N : ℕ) : ℝ) * γmax * frob H / δ := Real.sqrt_sq (by have := frob_nonneg H; positivity)

lemma boundedTransition_one_le {d : ℕ} (hd : 0 < d) {dt c : ℝ} (hdt : 0 < dt)
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hPhi : IsTransitionMatrix A Phi) (hbdd : BoundedTransition dt Phi c) : 1 ≤ c := by
  have h0 := hbdd 0 0 ⟨by simp, by simp [le_of_lt hdt]⟩ 0 ⟨by simp, by simp [le_of_lt hdt]⟩
  rw [(hPhi 0).1, transpose_one, one_mul] at h0
  have hq := (loewnerLE_iff.mp h0).2 (Pi.single ⟨0, hd⟩ 1)
  simp only [one_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
  have h1 : (Pi.single ⟨0, hd⟩ (1 : ℝ) : Fin d → ℝ) ⬝ᵥ Pi.single ⟨0, hd⟩ 1 = 1 := by
    simp [dotProduct, Pi.single_apply]
  rw [h1] at hq; linarith

lemma boundedTransition_step_eucNorm {d : ℕ} {dt c : ℝ} (hc : 0 ≤ c)
    {Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ} (hbdd : BoundedTransition dt Phi c)
    (n : ℕ) {s t : ℝ} (hs : s ∈ Set.Icc ((n : ℝ) * dt) (((n : ℝ) + 1) * dt))
    (ht : t ∈ Set.Icc ((n : ℝ) * dt) (((n : ℝ) + 1) * dt)) (v : Fin d → ℝ) :
    eucNorm (Phi s t *ᵥ v) ≤ Real.sqrt c * eucNorm v := by
  have h1 := (loewnerLE_iff.mp (hbdd n s hs t ht)).2 v
  have hl : v ⬝ᵥ (((Phi s t)ᵀ * Phi s t) *ᵥ v) = eucNormSq (Phi s t *ᵥ v) := by
    unfold eucNormSq; simpa [Matrix.mul_one] using quad_conj (1 : Matrix (Fin d) (Fin d) ℝ) (Phi s t) v
  have hsq : eucNormSq (Phi s t *ᵥ v) ≤ c * eucNormSq v := by
    simpa [hl, eucNormSq, smul_mulVec, one_mulVec, dotProduct_smul] using h1
  unfold eucNorm
  calc Real.sqrt (eucNormSq (Phi s t *ᵥ v)) ≤ Real.sqrt (c * eucNormSq v) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt c * Real.sqrt (eucNormSq v) := Real.sqrt_mul hc _

/-- Grönwall ODE uniqueness on `[a, b] ⊆ [0, b]`. -/
lemma ode_unique_on_Icc {N : ℕ} {F : ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hF : IsLocLipschitzField F) {a b : ℝ} (ha0 : 0 ≤ a)
    {X Y : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hX : ∀ t ∈ Set.Icc a b, HasMatDerivWithinAt X (F t (X t)) (Set.Icc a b) t)
    (hY : ∀ t ∈ Set.Icc a b, HasMatDerivWithinAt Y (F t (Y t)) (Set.Icc a b) t)
    (hinit : X a = Y a) :
    ∀ t ∈ Set.Icc a b, X t = Y t := by
  have hcontX : ContinuousOn X (Set.Icc a b) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => fun t ht => (hX t ht i j).continuousWithinAt
  have hcontY : ContinuousOn Y (Set.Icc a b) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => fun t ht => (hY t ht i j).continuousWithinAt
  by_contra hne; push Not at hne
  set S : Set ℝ := {t ∈ Set.Icc a b | X t ≠ Y t}
  have hS_ne : S.Nonempty := by obtain ⟨t, ht, hneq⟩ := hne; exact ⟨t, ht, hneq⟩
  have hS_bdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  set tstar := sInf S
  have htstar_ge : a ≤ tstar := le_csInf hS_ne fun t ht => ht.1.1
  have htstar_le : tstar ≤ b := (csInf_le hS_bdd hS_ne.some_mem).trans hS_ne.some_mem.1.2
  have htstar_mem : tstar ∈ Set.Icc a b := ⟨htstar_ge, htstar_le⟩
  have hXeqY : X tstar = Y tstar := by
    by_cases hta : tstar = a
    · rw [hta, hinit]
    · have ha_lt : a < tstar := lt_of_le_of_ne htstar_ge (Ne.symm hta)
      have hprev : ∀ t ∈ Set.Ico a tstar, X t = Y t := fun t ht => by
        by_contra hneq; exact not_le_of_gt ht.2 (csInf_le hS_bdd ⟨⟨ht.1, le_trans (le_of_lt ht.2) htstar_le⟩, hneq⟩)
      set seq : ℕ → ℝ := fun k => tstar - (tstar - a) / ((k : ℝ) + 2)
      have hseq_mem : ∀ k, seq k ∈ Set.Ico a tstar := fun k => by
        have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hdiv_pos : 0 < (tstar - a) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr ha_lt) hpos
        have hdiv_le : (tstar - a) / ((k : ℝ) + 2) ≤ tstar - a := by
          rw [div_le_iff₀ hpos]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
      have hseq_tend : Tendsto seq atTop (𝓝[Set.Icc a b] tstar) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun k => ⟨(hseq_mem k).1, le_trans (le_of_lt (hseq_mem k).2) htstar_le⟩⟩
        have h0 : Tendsto (fun k : ℕ => (tstar - a) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      have hX_tend := (hcontX tstar htstar_mem).tendsto.comp hseq_tend
      have hY_tend := (hcontY tstar htstar_mem).tendsto.comp hseq_tend
      rw [show X ∘ seq = Y ∘ seq from funext fun k => hprev (seq k) (hseq_mem k)] at hX_tend
      exact tendsto_nhds_unique hX_tend hY_tend
  obtain ⟨r, hr, K₀, hLip⟩ := hF b (X tstar)
  set K := max K₀ 0
  have hcont_frob : Continuous (frob : Matrix (Fin N) (Fin N) ℝ → ℝ) := by
    unfold frob
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ((continuous_apply j).comp (continuous_apply i)).pow 2)
  have hevX : ∀ᶠ t in 𝓝[Set.Icc a b] tstar, frob (X t - X tstar) < r :=
    (hcont_frob.continuousAt.comp_continuousWithinAt ((hcontX tstar htstar_mem).sub continuousWithinAt_const)).eventually
      (Iio_mem_nhds (by simpa [frob_eq_zero.mpr rfl] using hr))
  have hevY : ∀ᶠ t in 𝓝[Set.Icc a b] tstar, frob (Y t - X tstar) < r :=
    (hcont_frob.continuousAt.comp_continuousWithinAt ((hcontY tstar htstar_mem).sub continuousWithinAt_const)).eventually
      (Iio_mem_nhds (by simpa [hXeqY, frob_eq_zero.mpr rfl] using hr))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hevX.and hevY)
  set t1 := min b (tstar + δ / 2)
  have htstar_le_t1 : tstar ≤ t1 := le_min htstar_le (by linarith)
  have hsub_Icc : Set.Icc tstar t1 ⊆ Set.Icc a b := fun t ht => ⟨le_trans htstar_ge ht.1, le_trans ht.2 (min_le_left _ _)⟩
  set g : ℝ → ℝ := fun t => ∑ i : Fin N, ∑ j : Fin N, (X t i j - Y t i j) ^ 2
  set h : ℝ → ℝ := fun t => Real.exp (-2 * K * (t - tstar)) * g t
  have hh_deriv : ∀ t ∈ Set.Icc tstar t1, ∃ d : ℝ, d ≤ 0 ∧ HasDerivWithinAt h d (Set.Icc tstar t1) t := by
    intro t ht
    have ht_ab := hsub_Icc ht
    have ht_dist : dist t tstar < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [min_le_right b (tstar + δ / 2), ht.2]
    obtain ⟨hXr, hYr⟩ := hball ⟨Metric.mem_ball.mpr ht_dist, ht_ab⟩
    have hLip_t : frob (F t (X t) - F t (Y t)) ≤ K * frob (X t - Y t) :=
      (hLip t ⟨le_trans ha0 ht_ab.1, ht_ab.2⟩ (X t) (Y t) hXr hYr).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (frob_nonneg _))
    have hg_d : HasDerivWithinAt g
        (∑ i : Fin N, ∑ j : Fin N, 2 * (X t i j - Y t i j) * (F t (X t) i j - F t (Y t) i j))
        (Set.Icc tstar t1) t :=
      HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ => by
        simpa [mul_assoc] using (((hX t ht_ab i j).sub (hY t ht_ab i j)).mono hsub_Icc).fun_pow 2
    have hexp_d : HasDerivWithinAt (fun s => Real.exp (-2 * K * (s - tstar)))
        ((-2 * K) * Real.exp (-2 * K * (t - tstar))) (Set.Icc tstar t1) t := by
      have hlin : HasDerivWithinAt (fun s => -2 * K * (s - tstar)) (-2 * K) (Set.Icc tstar t1) t := by
        simpa using ((hasDerivWithinAt_id t (Set.Icc tstar t1)).sub_const tstar).const_mul (-2 * K)
      simpa [mul_comm] using hlin.exp
    set dg := ∑ i : Fin N, ∑ j : Fin N, 2 * (X t i j - Y t i j) * (F t (X t) i j - F t (Y t) i j)
    refine ⟨((-2 * K) * Real.exp (-2 * K * (t - tstar))) * g t +
        Real.exp (-2 * K * (t - tstar)) * dg, ?_, hexp_d.mul hg_d⟩
    have hcs : (∑ p : Fin N × Fin N, (X t p.1 p.2 - Y t p.1 p.2) *
        (F t (X t) p.1 p.2 - F t (Y t) p.1 p.2)) ^ 2 ≤
        (frob (X t - Y t)) ^ 2 * (frob (F t (X t) - F t (Y t))) ^ 2 := by
      rw [frob_sq, frob_sq, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      simpa [Matrix.sub_apply] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
        (fun p => X t p.1 p.2 - Y t p.1 p.2) (fun p => F t (X t) p.1 p.2 - F t (Y t) p.1 p.2)
    have hsum_eq : dg = 2 * ∑ p : Fin N × Fin N, (X t p.1 p.2 - Y t p.1 p.2) *
        (F t (X t) p.1 p.2 - F t (Y t) p.1 p.2) := by
      rw [Fintype.sum_prod_type]; simp only [dg, Finset.mul_sum]; congr 1; ext i; congr 1; ext j; ring
    have hdot_le : ∑ p : Fin N × Fin N, (X t p.1 p.2 - Y t p.1 p.2) *
        (F t (X t) p.1 p.2 - F t (Y t) p.1 p.2) ≤ frob (X t - Y t) * frob (F t (X t) - F t (Y t)) := by
      calc _ ≤ |∑ p : Fin N × Fin N, (X t p.1 p.2 - Y t p.1 p.2) * (F t (X t) p.1 p.2 - F t (Y t) p.1 p.2)| := le_abs_self _
        _ = Real.sqrt ((∑ p : Fin N × Fin N, (X t p.1 p.2 - Y t p.1 p.2) * (F t (X t) p.1 p.2 - F t (Y t) p.1 p.2)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((frob (X t - Y t)) ^ 2 * (frob (F t (X t) - F t (Y t))) ^ 2) := Real.sqrt_le_sqrt hcs
        _ = frob (X t - Y t) * frob (F t (X t) - F t (Y t)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (frob_nonneg _), Real.sqrt_sq (frob_nonneg _)]
    have hdg_le : dg ≤ 2 * K * g t := by
      rw [hsum_eq, show g t = (frob (X t - Y t)) ^ 2 from (frob_sq _).symm]
      have := mul_le_mul_of_nonneg_left hLip_t (frob_nonneg (X t - Y t)); nlinarith
    nlinarith [Real.exp_pos (-2 * K * (t - tstar))]
  have hh_anti : AntitoneOn h (Set.Icc tstar t1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc tstar t1)
    · intro t ht; obtain ⟨_, _, hd⟩ := hh_deriv t ht; exact hd.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht; obtain ⟨_, _, hd⟩ := hh_deriv t (Set.Ioo_subset_Icc_self ht)
      exact (hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; obtain ⟨d, hd0, hd⟩ := hh_deriv t (Set.Ioo_subset_Icc_self ht)
      rw [(hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]; exact hd0
  have heq_on : ∀ t ∈ Set.Icc tstar t1, X t = Y t := fun t ht => by
    have hle := hh_anti ⟨le_rfl, htstar_le_t1⟩ ht ht.1
    have ht0 : h tstar = 0 := by simp [h, g, hXeqY]
    rw [ht0] at hle
    have hg0 : g t = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hg_eq : g t = (frob (X t - Y t)) ^ 2 := by rw [frob_sq]; rfl
    rw [hg_eq] at hg0
    exact sub_eq_zero.mp (frob_eq_zero.mp (sq_eq_zero_iff.mp hg0))
  by_cases htb : tstar = b
  · obtain ⟨s, hs⟩ := hS_ne
    exact hs.2 (by rw [le_antisymm hs.1.2 (htb ▸ csInf_le hS_bdd hs), ← htb, hXeqY])
  · have htstar_lt_t1 : tstar < t1 := lt_min (lt_of_le_of_ne htstar_le htb) (by linarith)
    have hle_t1 : t1 ≤ tstar := le_csInf hS_ne fun s hs => by
      by_contra hlt; push Not at hlt; exact hs.2 (heq_on s ⟨csInf_le hS_bdd hs, le_of_lt hlt⟩)
    linarith

/-- Log-linear propagation on a segment `[a, b]` using M5 (`InvariantEKF.log_linear_property`)! -/
lemma segment_log_linear_propagation {N d : ℕ} {U : Type*} (left : Bool)
    (G : Set (Matrix (Fin N) (Fin N) ℝ)) (hG : IsMatrixLieGroup G)
    (L : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ) (hL : IsLieAlgebraCoords G L)
    (f : U → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) (hf : IsGroupAffine G f)
    (u : ℝ → U) (hreg : IsLocLipschitzField (fun t => f (u t)))
    (hcomplete : ∀ a ∈ G, ∃ χ, IsTrajectory G f u (Set.Ici 0) χ ∧ χ 0 = a)
    (A : U → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ t, 0 ≤ t → IsLinearization L (errField left f (u t)) (A (u t)))
    (χ : ℝ → Matrix (Fin N) (Fin N) ℝ) (hχ : IsTrajectory G f u (Set.Ici 0) χ)
    (Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ) (hPhi : IsTransitionMatrix (fun t => A (u t)) Phi)
    {a b : ℝ} (ha0 : 0 ≤ a)
    (x : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hx_ode : ∀ t ∈ Set.Icc a b, HasMatDerivWithinAt x (f (u t) (x t)) (Set.Icc a b) t)
    (ξa : Fin d → ℝ) (hinit : invError left (χ a) (x a) = expG L ξa) :
    ∀ t ∈ Set.Icc a b,
      x t ∈ G ∧ invError left (χ t) (x t) = expG L (Phi a t *ᵥ ξa) ∧
      x t = perturbed left L (χ t) (Phi a t *ᵥ ξa) := by
  set ξ : ℝ → Fin d → ℝ := fun t => Phi a t *ᵥ ξa
  have hξ_deriv : ∀ t : ℝ, HasDerivAt ξ (A (u t) *ᵥ ξ t) t := fun t => by
    rw [hasDerivAt_pi]; intro i
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ((hPhi a).2 t i j).mul_const (ξa j)
    have hrhs : ∑ j : Fin d, (A (u t) * Phi a t) i j * ξa j = (A (u t) *ᵥ ξ t) i := by
      change ((A (u t) * Phi a t) *ᵥ ξa) i = (A (u t) *ᵥ (Phi a t *ᵥ ξa)) i; rw [mulVec_mulVec]
    change HasDerivAt (fun s => ∑ j : Fin d, Phi a s i j * ξa j) ((A (u t) *ᵥ ξ t) i) t
    rw [← hrhs]; exact hsum
  have hexp_mem : ∀ v : Fin d → ℝ, expG L v ∈ G := fun v => by
    simpa [expG, one_smul] using (hL.2 (L v)).mp ⟨v, rfl⟩ 1
  have hχ0_mem : χ 0 ∈ G := hχ.1 0 (Set.mem_Ici.mpr le_rfl)
  have hχ0_unit : IsUnit (χ 0).det := (hG.2.1 (χ 0) hχ0_mem).1
  set c := perturbed left L (χ 0) (ξ 0)
  have hc_mem : c ∈ G := by
    unfold c perturbed; cases left <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hG.2.2.1 _ (hexp_mem _) _ hχ0_mem
    · exact hG.2.2.1 _ hχ0_mem _ (hexp_mem _)
  obtain ⟨χbar, hχbar, hχbar0⟩ := hcomplete c hc_mem
  have hξ0 : expG L (ξ 0) = invError left (χ 0) (χbar 0) := by
    rw [hχbar0]; unfold c perturbed invError; cases left <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [Matrix.mul_assoc, mul_nonsing_inv _ hχ0_unit, mul_one]
    · rw [← Matrix.mul_assoc, nonsing_inv_mul _ hχ0_unit, one_mul]
  have hloglin := InvariantEKF.log_linear_property left G hG L hL f hf u hreg hcomplete A hA
    χ χbar hχ hχbar ξ hξ0 (hξ_deriv 0).continuousAt.continuousWithinAt (fun t _ => hξ_deriv t)
  have hχa_unit : IsUnit (χ a).det := (hG.2.1 (χ a) (hχ.1 a ha0)).1
  have hχbar_a : χbar a = x a := by
    have h1 := hloglin a ha0; rw [show ξ a = ξa by simp [ξ, (hPhi a).1], ← hinit] at h1
    unfold invError at h1; cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1
    · calc χbar a = (χbar a * (χ a)⁻¹) * χ a := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hχa_unit, mul_one]
        _ = (x a * (χ a)⁻¹) * χ a := by rw [h1]
        _ = x a := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hχa_unit, mul_one]
    · calc χbar a = χ a * ((χ a)⁻¹ * χbar a) := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hχa_unit, one_mul]
        _ = χ a * ((χ a)⁻¹ * x a) := by rw [h1]
        _ = x a := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hχa_unit, one_mul]
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun t ht => le_trans ha0 ht.1
  have hχbar_ode : ∀ t ∈ Set.Icc a b, HasMatDerivWithinAt χbar (f (u t) (χbar t)) (Set.Icc a b) t :=
    fun t ht i j => (hχbar.2 t (hsub ht) i j).mono hsub
  have hx_eq := ode_unique_on_Icc hreg ha0 hx_ode hχbar_ode hχbar_a.symm
  intro t ht
  rw [hx_eq t ht]
  have hinv_t := hloglin t (hsub ht)
  have hχt_u := (hG.2.1 (χ t) (hχ.1 t (hsub ht))).1
  have hpert : χbar t = perturbed left L (χ t) (Phi a t *ᵥ ξa) := by
    unfold invError at hinv_t; unfold perturbed; cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at hinv_t ⊢
    · rw [← hinv_t, Matrix.mul_assoc, nonsing_inv_mul _ hχt_u, mul_one]
    · rw [← hinv_t, ← Matrix.mul_assoc, mul_nonsing_inv _ hχt_u, one_mul]
  exact ⟨hχbar.1 t (hsub ht), hinv_t, hpert⟩

lemma hasMatDerivAt_mul {m n p : Type*} [Fintype n]
    {X : ℝ → Matrix m n ℝ} {Y : ℝ → Matrix n p ℝ}
    {DX : Matrix m n ℝ} {DY : Matrix n p ℝ} {t : ℝ}
    (hX : HasMatDerivAt X DX t) (hY : HasMatDerivAt Y DY t) :
    HasMatDerivAt (fun s => X s * Y s) (DX * Y t + X t * DY) t := by
  intro i k
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun j _ => (hX i j).mul (hY j k)

lemma hasMatDerivWithinAt_mul {m n p : Type*} [Fintype n]
    {X : ℝ → Matrix m n ℝ} {Y : ℝ → Matrix n p ℝ}
    {DX : Matrix m n ℝ} {DY : Matrix n p ℝ} {S : Set ℝ} {t : ℝ}
    (hX : HasMatDerivWithinAt X DX S t) (hY : HasMatDerivWithinAt Y DY S t) :
    HasMatDerivWithinAt (fun s => X s * Y s) (DX * Y t + X t * DY) S t := by
  intro i k
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using
    HasDerivWithinAt.fun_sum fun j _ => (hX i j).mul (hY j k)

lemma hasMatDerivAt_inv {d : ℕ} {X : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {D : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hX : HasMatDerivAt X D t) (hu : IsUnit (X t).det) :
    HasMatDerivAt (fun s => (X s)⁻¹) (-(X t)⁻¹ * D * (X t)⁻¹) t := by
  have hcontX : ContinuousAt X t :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hX i j).continuousAt
  have hcont_det : ContinuousAt (fun s => (X s).det) t :=
    continuous_id.matrix_det.continuousAt.comp hcontX
  have hne_det : (X t).det ≠ 0 := isUnit_iff_ne_zero.mp hu
  have hev_unit : ∀ᶠ s in 𝓝 t, IsUnit (X s).det :=
    (hcont_det.eventually_ne hne_det).mono fun _ hs => isUnit_iff_ne_zero.mpr hs
  have hcont_inv : ContinuousAt (fun s => (X s)⁻¹) t := by
    have hinv_eq : (fun s => (X s)⁻¹) = fun s => (X s).det⁻¹ • (X s).adjugate := by
      ext s i j; simp [Matrix.inv_def, Matrix.smul_apply]
    rw [hinv_eq]
    exact (hcont_det.inv₀ hne_det).smul (continuous_id.matrix_adjugate.continuousAt.comp hcontX)
  intro i j
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_eq : ∀ᶠ s in 𝓝[≠] t,
      slope (fun r => (X r)⁻¹ i j) t s = (-((X s)⁻¹ * ((s - t)⁻¹ • (X s - X t)) * (X t)⁻¹)) i j := by
    filter_upwards [nhdsWithin_le_nhds hev_unit, self_mem_nhdsWithin] with s hs_u _
    have hsub : (X s)⁻¹ - (X t)⁻¹ = -(X s)⁻¹ * (X s - X t) * (X t)⁻¹ := by
      calc (X s)⁻¹ - (X t)⁻¹
          = (X s)⁻¹ * (X t * (X t)⁻¹) - ((X s)⁻¹ * X s) * (X t)⁻¹ := by
            rw [mul_nonsing_inv _ hu, nonsing_inv_mul _ hs_u, Matrix.mul_one, Matrix.one_mul]
        _ = (X s)⁻¹ * (X t - X s) * (X t)⁻¹ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = -(X s)⁻¹ * (X s - X t) * (X t)⁻¹ := by
            have : X t - X s = -(X s - X t) := by abel
            rw [this, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul]
    simp only [slope_def_field]
    have hmul : (s - t)⁻¹ * ((X s)⁻¹ i j - (X t)⁻¹ i j) = ((s - t)⁻¹ • ((X s)⁻¹ - (X t)⁻¹)) i j := by simp
    rw [div_eq_inv_mul, hmul, hsub]; simp
  refine Tendsto.congr' (EventuallyEq.symm hslope_eq) ?_
  have hquot : Tendsto (fun s => (s - t)⁻¹ • (X s - X t)) (𝓝[≠] t) (𝓝 D) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => by
      have hab := hasDerivAt_iff_tendsto_slope.mp (hX a b)
      exact hab.congr fun s => by
        change (s - t)⁻¹ • (X s a b - X t a b) = ((s - t)⁻¹ • (X s - X t)) a b
        simp [Matrix.smul_apply, Matrix.sub_apply]
  have hprod : Tendsto (fun s => -((X s)⁻¹ * ((s - t)⁻¹ • (X s - X t)) * (X t)⁻¹))
      (𝓝[≠] t) (𝓝 (-((X t)⁻¹ * D * (X t)⁻¹))) :=
    (((hcont_inv.tendsto.mono_left nhdsWithin_le_nhds).mul hquot).mul tendsto_const_nhds).neg
  simpa [Matrix.neg_mul] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hprod i) j)

lemma transitionMatrix_props {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ} (hPhi : IsTransitionMatrix A Phi) :
    (∀ s t, IsUnit (Phi s t).det) ∧
    (∀ s t u, Phi t u * Phi s t = Phi s u) ∧
    (∀ s t, (Phi s t)⁻¹ = Phi t s) := by
  have hlocal : ∀ t0 : ℝ, ∃ δ > 0, (∀ r ∈ Metric.ball t0 δ, IsUnit (Phi t0 r).det) ∧
      ∀ (Y : ℝ → Matrix (Fin d) (Fin d) ℝ),
        (∀ r ∈ Metric.ball t0 δ, HasMatDerivAt Y (A r * Y r) r) →
        ∀ r ∈ Metric.ball t0 δ, Y r = Phi t0 r * Y t0 := by
    intro t0
    have hcont : ContinuousAt (fun r => (Phi t0 r).det) t0 :=
      continuous_id.matrix_det.continuousAt.comp
        (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ((hPhi t0).2 t0 i j).continuousAt)
    have h1 : (Phi t0 t0).det = 1 := by rw [(hPhi t0).1, det_one]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hcont.eventually_ne (by rw [h1]; exact one_ne_zero))
    refine ⟨δ, hδ, fun r hr => isUnit_iff_ne_zero.mpr (hball r hr), fun Y hY r hr => ?_⟩
    have hZ0 : ∀ x ∈ Metric.ball t0 δ, HasMatDerivAt (fun s => (Phi t0 s)⁻¹ * Y s) 0 x := by
      intro x hx
      have hmul := hasMatDerivAt_mul (hasMatDerivAt_inv ((hPhi t0).2 x)
        (isUnit_iff_ne_zero.mpr (hball x hx))) (hY x hx)
      have hzero : -(Phi t0 x)⁻¹ * (A x * Phi t0 x) * (Phi t0 x)⁻¹ * Y x +
          (Phi t0 x)⁻¹ * (A x * Y x) = 0 := by
        calc _ = -(Phi t0 x)⁻¹ * A x * (Phi t0 x * (Phi t0 x)⁻¹) * Y x + (Phi t0 x)⁻¹ * A x * Y x := by
              simp only [Matrix.mul_assoc, Matrix.neg_mul]
          _ = -(Phi t0 x)⁻¹ * A x * Y x + (Phi t0 x)⁻¹ * A x * Y x := by
              rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hball x hx)), Matrix.mul_one]
          _ = 0 := by simp
      rwa [hzero] at hmul
    have hconst : (Phi t0 r)⁻¹ * Y r = (Phi t0 t0)⁻¹ * Y t0 := by
      ext i j
      set f : ℝ → ℝ := fun s => ((Phi t0 s)⁻¹ * Y s) i j
      have hf : ∀ x ∈ Metric.ball t0 δ, HasDerivAt f 0 x := fun x hx => hZ0 x hx i j
      rcases lt_trichotomy r t0 with hlt | rfl | hlt
      · have hsub : Set.Icc r t0 ⊆ Metric.ball t0 δ :=
          (convex_ball t0 δ).ordConnected.out hr (Metric.mem_ball_self hδ)
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt
          (fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hf x (hsub (Set.Ioo_subset_Icc_self hx)))
        have := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt)); linarith
      · rfl
      · have hsub : Set.Icc t0 r ⊆ Metric.ball t0 δ :=
          (convex_ball t0 δ).ordConnected.out (Metric.mem_ball_self hδ) hr
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt
          (fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hf x (hsub (Set.Ioo_subset_Icc_self hx)))
        have := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt)); linarith
    rw [(hPhi t0).1, inv_one, Matrix.one_mul] at hconst
    calc Y r = (Phi t0 r * (Phi t0 r)⁻¹) * Y r := by
          rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hball r hr)), Matrix.one_mul]
      _ = Phi t0 r * ((Phi t0 r)⁻¹ * Y r) := by rw [Matrix.mul_assoc]
      _ = Phi t0 r * Y t0 := by rw [hconst]
  have hunit : ∀ s t, IsUnit (Phi s t).det := by
    intro s; set U : Set ℝ := {r | IsUnit (Phi s r).det}
    have hclopen : IsClopen U := by
      constructor
      · rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro t0 ht0
        obtain ⟨δ, hδ, _, huniq⟩ := hlocal t0
        refine ⟨δ, hδ, fun r hr => ?_⟩
        simp only [Set.mem_compl_iff, U, Set.mem_ofPred_eq] at ht0 ⊢
        rw [huniq (fun x => Phi s x) (fun x _ => (hPhi s).2 x) r hr, det_mul]
        intro hu; exact ht0 (IsUnit.mul_iff.mp hu).2
      · rw [Metric.isOpen_iff]; intro t0 ht0
        obtain ⟨δ, hδ, hball_u, huniq⟩ := hlocal t0
        refine ⟨δ, hδ, fun r hr => ?_⟩
        show IsUnit (Phi s r).det
        rw [huniq (fun x => Phi s x) (fun x _ => (hPhi s).2 x) r hr, det_mul]
        exact (hball_u r hr).mul ht0
    have hU : U = Set.univ := hclopen.eq_univ ⟨s, by simp [U, (hPhi s).1]⟩
    intro t
    have htU : t ∈ U := by rw [hU]; trivial
    exact htU
  have hcocycle : ∀ s t u, Phi t u * Phi s t = Phi s u := by
    intro s t u
    have hZ0 : ∀ x : ℝ, HasMatDerivAt (fun r => (Phi t r)⁻¹ * Phi s r) 0 x := by
      intro x
      have hmul := hasMatDerivAt_mul (hasMatDerivAt_inv ((hPhi t).2 x) (hunit t x)) ((hPhi s).2 x)
      have hzero : -(Phi t x)⁻¹ * (A x * Phi t x) * (Phi t x)⁻¹ * Phi s x +
          (Phi t x)⁻¹ * (A x * Phi s x) = 0 := by
        calc _ = -(Phi t x)⁻¹ * A x * (Phi t x * (Phi t x)⁻¹) * Phi s x + (Phi t x)⁻¹ * A x * Phi s x := by
              simp only [Matrix.mul_assoc, Matrix.neg_mul]
          _ = -(Phi t x)⁻¹ * A x * Phi s x + (Phi t x)⁻¹ * A x * Phi s x := by
              rw [mul_nonsing_inv _ (hunit t x), Matrix.mul_one]
          _ = 0 := by simp
      rwa [hzero] at hmul
    have hconst : (Phi t u)⁻¹ * Phi s u = (Phi t t)⁻¹ * Phi s t := by
      ext i j
      exact is_const_of_deriv_eq_zero (fun x => (hZ0 x i j).differentiableAt)
        (fun x => (hZ0 x i j).deriv) u t
    rw [(hPhi t).1, inv_one, Matrix.one_mul] at hconst
    calc Phi t u * Phi s t = Phi t u * ((Phi t u)⁻¹ * Phi s u) := by rw [hconst]
      _ = (Phi t u * (Phi t u)⁻¹) * Phi s u := by rw [Matrix.mul_assoc]
      _ = Phi s u := by rw [mul_nonsing_inv _ (hunit t u), Matrix.one_mul]
  exact ⟨hunit, hcocycle, fun s t => Matrix.inv_eq_right_inv (by rw [hcocycle t s t, (hPhi t).1])⟩

/-- Single-step Lyapunov non-increase across propagation + Kalman update. -/
lemma single_step_lyap_mono {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hPhi : IsTransitionMatrix A Phi)
    {P Q : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hP : ∀ t ∈ Set.Icc a b, HasMatDerivWithinAt P (A t * P t + P t * (A t)ᵀ + Q t) (Set.Icc a b) t)
    (hQ_psd : ∀ t ∈ Set.Icc a b, (Q t).PosSemidef)
    (hPa_pd : (P a).PosDef) (hPb_pd : (P b).PosDef)
    (H : Matrix ι (Fin d) ℝ) {Nn : Matrix ι ι ℝ} (hNn_pd : Nn.PosDef)
    {Pplus : Matrix (Fin d) (Fin d) ℝ} (hPplus_pd : Pplus.PosDef)
    (hPplus_eq : Pplus = (1 - kalmanGain (P b) H Nn * H) * P b)
    (u : Fin d → ℝ) :
    ((1 - kalmanGain (P b) H Nn * H) *ᵥ (Phi a b *ᵥ u)) ⬝ᵥ
      (Pplus⁻¹ *ᵥ ((1 - kalmanGain (P b) H Nn * H) *ᵥ (Phi a b *ᵥ u))) ≤
      u ⬝ᵥ ((P a)⁻¹ *ᵥ u) := by
  obtain ⟨hunit, hcocycle, hinv⟩ := transitionMatrix_props hPhi
  -- Part 1: Propagation monotonicity: (Phi a b *ᵥ u)ᵀ (P b)⁻¹ (Phi a b *ᵥ u) ≤ uᵀ (P a)⁻¹ u
  have hprop : (Phi a b *ᵥ u) ⬝ᵥ ((P b)⁻¹ *ᵥ (Phi a b *ᵥ u)) ≤ u ⬝ᵥ ((P a)⁻¹ *ᵥ u) := by
    set Z : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s => Phi s a * P s * (Phi s a)ᵀ
    have hZ_deriv : ∀ s ∈ Set.Icc a b,
        HasMatDerivWithinAt Z (Phi s a * Q s * (Phi s a)ᵀ) (Set.Icc a b) s := by
      intro s hs
      have hinv_eq : (fun r => Phi r a) = (fun r => (Phi a r)⁻¹) := funext fun r => (hinv a r).symm
      have hPhi_d : HasMatDerivAt (fun r => Phi r a) (-(Phi s a * A s)) s := by
        rw [hinv_eq]
        have hd := hasMatDerivAt_inv ((hPhi a).2 s) (hunit a s)
        have heq : -(Phi a s)⁻¹ * (A s * Phi a s) * (Phi a s)⁻¹ = -(Phi s a * A s) := by
          calc _ = -((Phi a s)⁻¹ * A s * (Phi a s * (Phi a s)⁻¹)) := by
                simp only [Matrix.neg_mul, Matrix.mul_assoc]
            _ = -(Phi s a * A s) := by rw [mul_nonsing_inv _ (hunit a s), Matrix.mul_one, hinv a s]
        rwa [heq] at hd
      have hPhi_dw : HasMatDerivWithinAt (fun r => Phi r a) (-(Phi s a * A s)) (Set.Icc a b) s :=
        fun i j => (hPhi_d i j).hasDerivWithinAt
      have hPhiT_dw : HasMatDerivWithinAt (fun r => (Phi r a)ᵀ) (-(Phi s a * A s))ᵀ (Set.Icc a b) s :=
        fun i j => hPhi_dw j i
      have h2 := hasMatDerivWithinAt_mul (hasMatDerivWithinAt_mul hPhi_dw (hP s hs)) hPhiT_dw
      have hsimp : (-(Phi s a * A s) * P s + Phi s a * (A s * P s + P s * (A s)ᵀ + Q s)) * (Phi s a)ᵀ +
          Phi s a * P s * (-(Phi s a * A s))ᵀ = Phi s a * Q s * (Phi s a)ᵀ := by
        simp only [transpose_neg, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul,
          Matrix.mul_neg, Matrix.mul_assoc]; abel
      rwa [hsimp] at h2
    have hPa_le_Zb : LoewnerLE (P a) (Z b) := by
      rw [loewnerLE_iff]
      refine ⟨by simp [Z, transpose_sub, transpose_mul, (posDef_iff_real.mp hPa_pd).1,
        (posDef_iff_real.mp hPb_pd).1, Matrix.mul_assoc], fun v => ?_⟩
      set fv : ℝ → ℝ := fun s => v ⬝ᵥ (Z s *ᵥ v)
      have hfv_d : ∀ s ∈ Set.Icc a b,
          HasDerivWithinAt fv (v ⬝ᵥ ((Phi s a * Q s * (Phi s a)ᵀ) *ᵥ v)) (Set.Icc a b) s := fun s hs => by
        show HasDerivWithinAt (fun r => ∑ i, v i * ∑ j, Z r i j * v j)
          (∑ i, v i * ∑ j, (Phi s a * Q s * (Phi s a)ᵀ) i j * v j) (Set.Icc a b) s
        exact HasDerivWithinAt.fun_sum fun i _ =>
          (HasDerivWithinAt.fun_sum fun j _ => (hZ_deriv s hs i j).mul_const (v j)).const_mul (v i)
      have hmono : MonotoneOn fv (Set.Icc a b) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
        · intro s hs; exact (hfv_d s hs).continuousWithinAt
        · intro s hs; rw [interior_Icc] at hs
          exact ((hfv_d s (Set.Ioo_subset_Icc_self hs)).hasDerivAt
            (Icc_mem_nhds hs.1 hs.2)).differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Icc] at hs
          have hda := (hfv_d s (Set.Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
          rw [hda.deriv]
          have hq := (posSemidef_iff_real.mp (hQ_psd s (Set.Ioo_subset_Icc_self hs))).2 ((Phi s a)ᵀ *ᵥ v)
          have heq : v ⬝ᵥ ((Phi s a * Q s * (Phi s a)ᵀ) *ᵥ v) =
              ((Phi s a)ᵀ *ᵥ v) ⬝ᵥ (Q s *ᵥ ((Phi s a)ᵀ *ᵥ v)) := by
            simpa [transpose_transpose] using quad_conj (Q s) (Phi s a)ᵀ v
          rwa [heq]
      have hZa : Z a = P a := by simp [Z, (hPhi a).1]
      simpa [fv, hZa] using hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hconj : LoewnerLE (Phi a b * P a * (Phi a b)ᵀ) (P b) := by
      have h1 := loewnerLE_conj' hPa_le_Zb (Phi a b)
      have hZb_back : Phi a b * Z b * (Phi a b)ᵀ = P b := by
        have hc1 : Phi a b * Phi b a = 1 := by rw [hcocycle b a b, (hPhi b).1]
        have hc2 : (Phi b a)ᵀ * (Phi a b)ᵀ = 1 := by rw [← transpose_mul, hc1, transpose_one]
        calc _ = (Phi a b * Phi b a) * P b * ((Phi b a)ᵀ * (Phi a b)ᵀ) := by simp only [Z, Matrix.mul_assoc]
          _ = P b := by rw [hc1, hc2, Matrix.one_mul, Matrix.mul_one]
      rwa [hZb_back] at h1
    have hA_pd : (Phi a b * P a * (Phi a b)ᵀ).PosDef := by
      rw [posDef_iff_real]
      refine ⟨by simp [transpose_mul, (posDef_iff_real.mp hPa_pd).1, Matrix.mul_assoc], fun v hv => ?_⟩
      have hTv_ne : (Phi a b)ᵀ *ᵥ v ≠ 0 := by
        intro h0; apply hv
        have hTinv : (Phi b a)ᵀ * (Phi a b)ᵀ = 1 := by
          rw [← transpose_mul, hcocycle b a b, (hPhi b).1, transpose_one]
        calc v = ((Phi b a)ᵀ * (Phi a b)ᵀ) *ᵥ v := by rw [hTinv, one_mulVec]
          _ = (Phi b a)ᵀ *ᵥ ((Phi a b)ᵀ *ᵥ v) := by rw [← mulVec_mulVec]
          _ = 0 := by rw [h0, mulVec_zero]
      have hq := (posDef_iff_real.mp hPa_pd).2 ((Phi a b)ᵀ *ᵥ v) hTv_ne
      simpa [transpose_transpose] using (quad_conj (P a) (Phi a b)ᵀ v).symm ▸ hq
    have hA_inv : (Phi a b * P a * (Phi a b)ᵀ)⁻¹ = (Phi b a)ᵀ * (P a)⁻¹ * Phi b a := by
      apply Matrix.inv_eq_right_inv
      have hc1 : Phi a b * Phi b a = 1 := by rw [hcocycle b a b, (hPhi b).1]
      have hc2 : (Phi a b)ᵀ * (Phi b a)ᵀ = 1 := by rw [← transpose_mul, hcocycle a b a, (hPhi a).1, transpose_one]
      calc (Phi a b * P a * (Phi a b)ᵀ) * ((Phi b a)ᵀ * (P a)⁻¹ * Phi b a)
          = Phi a b * P a * ((Phi a b)ᵀ * (Phi b a)ᵀ) * (P a)⁻¹ * Phi b a := by simp only [Matrix.mul_assoc]
        _ = Phi a b * (P a * (P a)⁻¹) * Phi b a := by rw [hc2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_nonsing_inv _ (posDef_isUnit_det hPa_pd), Matrix.mul_one, hc1]
    have hinv_le := loewnerLE_inv_anti hA_pd hPb_pd hconj
    rw [hA_inv] at hinv_le
    have hq := (loewnerLE_iff.mp hinv_le).2 (Phi a b *ᵥ u)
    have hrhs : (Phi a b *ᵥ u) ⬝ᵥ (((Phi b a)ᵀ * (P a)⁻¹ * Phi b a) *ᵥ (Phi a b *ᵥ u)) =
        u ⬝ᵥ ((P a)⁻¹ *ᵥ u) := by
      rw [quad_conj, mulVec_mulVec, hcocycle a b a, (hPhi a).1, one_mulVec]
    rwa [hrhs] at hq
  -- Part 2: Kalman update non-increase: ((1 - L H) z)ᵀ Pplus⁻¹ ((1 - L H) z) ≤ zᵀ (P b)⁻¹ z
  set z := Phi a b *ᵥ u
  set L := kalmanGain (P b) H Nn
  set S := H * P b * Hᵀ + Nn
  have hS_pd : S.PosDef := by
    have h0 : LoewnerLE (0 : Matrix (Fin d) (Fin d) ℝ) (P b) := by
      simpa [LoewnerLE] using posDef_posSemidef hPb_pd
    have h1 : (H * P b * Hᵀ).PosSemidef := by simpa [LoewnerLE] using loewnerLE_conj' h0 H
    rw [posDef_iff_real] at hNn_pd ⊢; rw [posSemidef_iff_real] at h1
    exact ⟨by simp [S, transpose_add, h1.1, hNn_pd.1], fun x hx => by
      dsimp [S]; rw [add_mulVec, dotProduct_add]; linarith [h1.2 x, hNn_pd.2 x hx]⟩
  have hPplus_inv_mul : Pplus⁻¹ * (1 - L * H) = (P b)⁻¹ := by
    calc Pplus⁻¹ * (1 - L * H)
        = Pplus⁻¹ * ((1 - L * H) * (P b * (P b)⁻¹)) := by
          rw [mul_nonsing_inv _ (posDef_isUnit_det hPb_pd), Matrix.mul_one]
      _ = (Pplus⁻¹ * ((1 - L * H) * P b)) * (P b)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (P b)⁻¹ := by rw [← hPplus_eq, nonsing_inv_mul _ (posDef_isUnit_det hPplus_pd), Matrix.one_mul]
  have hLTP : Lᵀ * (P b)⁻¹ = S⁻¹ * H := by
    have hsymS := (posDef_iff_real.mp (posDef_inv hS_pd)).1
    have hsymP := (posDef_iff_real.mp hPb_pd).1
    calc Lᵀ * (P b)⁻¹ = (S⁻¹)ᵀ * (Hᵀ)ᵀ * (P b)ᵀ * (P b)⁻¹ := by
          simp only [L, kalmanGain, S, transpose_mul, Matrix.mul_assoc]
      _ = S⁻¹ * H * (P b * (P b)⁻¹) := by rw [hsymS, transpose_transpose, hsymP]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ * H := by rw [mul_nonsing_inv _ (posDef_isUnit_det hPb_pd), Matrix.mul_one]
  have hident : (1 - L * H)ᵀ * Pplus⁻¹ * (1 - L * H) = (P b)⁻¹ - Hᵀ * S⁻¹ * H := by
    calc (1 - L * H)ᵀ * Pplus⁻¹ * (1 - L * H)
        = (1 - L * H)ᵀ * (Pplus⁻¹ * (1 - L * H)) := by rw [Matrix.mul_assoc]
      _ = (1 - Hᵀ * Lᵀ) * (P b)⁻¹ := by rw [hPplus_inv_mul, transpose_sub, transpose_one, transpose_mul]
      _ = (P b)⁻¹ - Hᵀ * (Lᵀ * (P b)⁻¹) := by simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = (P b)⁻¹ - Hᵀ * S⁻¹ * H := by rw [hLTP, Matrix.mul_assoc]
  have hupd : ((1 - L * H) *ᵥ z) ⬝ᵥ (Pplus⁻¹ *ᵥ ((1 - L * H) *ᵥ z)) ≤ z ⬝ᵥ ((P b)⁻¹ *ᵥ z) := by
    rw [← quad_conj, hident, sub_mulVec, dotProduct_sub]
    have hnn : 0 ≤ z ⬝ᵥ ((Hᵀ * S⁻¹ * H) *ᵥ z) := by
      rw [quad_conj]; exact (posSemidef_iff_real.mp (posDef_posSemidef (posDef_inv hS_pd))).2 (H *ᵥ z)
    linarith
  exact le_trans hupd hprop

lemma lyap_sqrt_bounds {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} {γmin γmax : ℝ}
    (hγmin : 0 < γmin) (hγmax : 0 < γmax) (hpd : P.PosDef)
    (hlo : LoewnerLE (γmin • (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (hhi : LoewnerLE P (γmax • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (v : Fin d → ℝ) :
    let W := Real.sqrt (v ⬝ᵥ (P⁻¹ *ᵥ v))
    eucNorm v ≤ Real.sqrt γmax * W ∧
    W ≤ (Real.sqrt γmin)⁻¹ * eucNorm v ∧
    ‖v‖ ≤ Real.sqrt γmax * W ∧
    W ≤ (Real.sqrt γmin)⁻¹ * Real.sqrt d * ‖v‖ := by
  intro W
  have hinv_hi := loewnerLE_inv_smul_one hγmin hpd hlo
  have hinv_lo := loewnerLE_smul_one_inv hγmax hpd hhi
  have hq_lo : γmax⁻¹ * eucNormSq v ≤ v ⬝ᵥ (P⁻¹ *ᵥ v) := by
    simpa [eucNormSq, smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hinv_lo).2 v
  have hq_hi : v ⬝ᵥ (P⁻¹ *ᵥ v) ≤ γmin⁻¹ * eucNormSq v := by
    simpa [eucNormSq, smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hinv_hi).2 v
  have heuc_le : eucNorm v ≤ Real.sqrt γmax * W := by
    have h1 : eucNormSq v ≤ γmax * (v ⬝ᵥ (P⁻¹ *ᵥ v)) := by
      have := mul_le_mul_of_nonneg_left hq_lo (le_of_lt hγmax)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hγmax), one_mul] at this
    calc eucNorm v = Real.sqrt (eucNormSq v) := rfl
      _ ≤ Real.sqrt (γmax * (v ⬝ᵥ (P⁻¹ *ᵥ v))) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt γmax * W := Real.sqrt_mul (le_of_lt hγmax) _
  have hW_le : W ≤ (Real.sqrt γmin)⁻¹ * eucNorm v := by
    calc W = Real.sqrt (v ⬝ᵥ (P⁻¹ *ᵥ v)) := rfl
      _ ≤ Real.sqrt (γmin⁻¹ * eucNormSq v) := Real.sqrt_le_sqrt hq_hi
      _ = Real.sqrt γmin⁻¹ * eucNorm v := Real.sqrt_mul (inv_nonneg.mpr (le_of_lt hγmin)) _
      _ = (Real.sqrt γmin)⁻¹ * eucNorm v := by rw [Real.sqrt_inv]
  refine ⟨heuc_le, hW_le, le_trans (norm_le_eucNorm v) heuc_le, ?_⟩
  calc W ≤ (Real.sqrt γmin)⁻¹ * eucNorm v := hW_le
    _ ≤ (Real.sqrt γmin)⁻¹ * (Real.sqrt d * ‖v‖) :=
        mul_le_mul_of_nonneg_left (eucNorm_le_sqrt_card_mul_norm v) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (Real.sqrt γmin)⁻¹ * Real.sqrt d * ‖v‖ := by ring

lemma iekf_stable_dim_zero {N K : ℕ} {U : Type*} (left : Bool)
    (G : Set (Matrix (Fin N) (Fin N) ℝ)) (hG : IsMatrixLieGroup G)
    (L : (Fin 0 → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ)
    (f : U → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → U) (hreg : IsLocLipschitzField (fun t => f (u t)))
    (A : U → Matrix (Fin 0) (Fin 0) ℝ) (dvec : Fin K → Fin N → ℝ) (dt : ℝ) (hdt : 0 < dt)
    (Qhat : ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin 0) (Fin 0) ℝ)
    (Nhat : ℕ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin K × Fin N) (Fin K × Fin N) ℝ)
    (χ : ℝ → Matrix (Fin N) (Fin N) ℝ) (hχ : IsTrajectory G f u (Set.Ici 0) χ)
    (P0 : Matrix (Fin 0) (Fin 0) ℝ)
    {rG Clog : ℝ} (hrG : 0 < rG)
    (hlog_chart : ∀ η ∈ G, frob (η - 1) < rG → ∃ ξ : Fin 0 → ℝ, expG L ξ = η ∧ ‖ξ‖ ≤ Clog * frob (η - 1)) :
    ∃ ε > 0, ∀ t0 : ℝ, 0 ≤ t0 → ∀ χhat0 ∈ G,
      ∀ (xs : ℕ → ℝ → Matrix (Fin N) (Fin N) ℝ) (Ps : ℕ → ℝ → Matrix (Fin 0) (Fin 0) ℝ),
        IsIEKFRun left L f u A dvec dt Qhat Nhat χ t0 χhat0 P0 xs Ps →
        invErrDist left (χ t0) χhat0 < ε →
        Tendsto (fun t => invErrDist left (χ t) (piecewiseRun xs dt t)) atTop (𝓝 0) := by
  refine ⟨rG, hrG, fun t0 ht0 χhat0 hχhat0 xs Ps hrun hdist => ?_⟩
  set n0 := ⌊t0 / dt⌋₊
  have hn0_le : (n0 : ℝ) * dt ≤ t0 := (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht0 (le_of_lt hdt)))
  have hn0_lt : t0 < ((n0 : ℝ) + 1) * dt := (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t0 / dt))
  have hη0_G : invError left (χ t0) χhat0 ∈ G := by
    have hχt0 := hχ.1 t0 ht0
    unfold invError; cases left <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hG.2.2.1 _ hχhat0 _ (hG.2.1 _ hχt0).2
    · exact hG.2.2.1 _ (hG.2.1 _ hχt0).2 _ hχhat0
  obtain ⟨ξ0, hξ0_eq, _⟩ := hlog_chart _ hη0_G hdist
  have hξ0_zero : expG L ξ0 = 1 := by rw [Subsingleton.elim ξ0 0, expG, map_zero, NormedSpace.exp_zero]
  rw [hξ0_zero] at hξ0_eq
  have hinit_eq : χhat0 = χ t0 := by
    have hu := (hG.2.1 _ (hχ.1 t0 ht0)).1
    unfold invError at hξ0_eq; cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at hξ0_eq
    · calc χhat0 = (χhat0 * (χ t0)⁻¹) * χ t0 := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, mul_one]
        _ = χ t0 := by rw [← hξ0_eq, one_mul]
    · calc χhat0 = χ t0 * ((χ t0)⁻¹ * χhat0) := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu, one_mul]
        _ = χ t0 := by rw [← hξ0_eq, mul_one]
  have hseg_eq : ∀ n : ℕ, n0 ≤ n → ∀ t ∈ segIcc t0 dt n, xs n t = χ t := by
    intro n hn; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
    induction r with
    | zero =>
      simp only [add_zero]
      have ha : max t0 ((n0 : ℝ) * dt) = t0 := max_eq_left hn0_le
      have hrun0 := hrun.2 n0 hn0_lt
      have hsub : segIcc t0 dt n0 ⊆ Set.Ici 0 := fun t ht => le_trans ht0 (le_trans (le_max_left _ _) ht.1)
      exact ode_unique_on_Icc hreg (le_trans ht0 (le_max_left _ _)) hrun0.2.1
        (fun t ht i j => (hχ.2 t (hsub ht) i j).mono hsub) (by rw [ha, hrun0.1 hn0_le, hinit_eq])
    | succ r ih =>
      have hlt_r : t0 < (((n0 + r : ℕ) : ℝ) + 1) * dt := by
        have : (n0 : ℝ) ≤ ((n0 + r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n0 r
        nlinarith only [hn0_lt, this, hdt]
      have hlt_s : t0 < (((n0 + (r + 1) : ℕ) : ℝ) + 1) * dt := by
        have : (n0 : ℝ) ≤ ((n0 + (r + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n0 (r + 1)
        nlinarith only [hn0_lt, this, hdt]
      have ha_s : max t0 (((n0 + (r + 1) : ℕ) : ℝ) * dt) = (((n0 + r : ℕ) : ℝ) + 1) * dt := by
        have hcast : ((n0 + (r + 1) : ℕ) : ℝ) = ((n0 + r : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]; exact max_eq_right (le_of_lt hlt_r)
      have hprev_end : xs (n0 + r) ((((n0 + r : ℕ) : ℝ) + 1) * dt) = χ ((((n0 + r : ℕ) : ℝ) + 1) * dt) :=
        ih _ ⟨max_le (le_of_lt hlt_r) (by linarith only [hdt]), le_rfl⟩
      have hupd0 : xs (n0 + (r + 1)) (max t0 (((n0 + (r + 1) : ℕ) : ℝ) * dt)) =
          χ (max t0 (((n0 + (r + 1) : ℕ) : ℝ) * dt)) := by
        rw [ha_s, show n0 + (r + 1) = (n0 + r) + 1 by omega, (hrun.2 (n0 + r) hlt_r).2.2, hprev_end]
        unfold iekfUpdate
        have h1 : ∀ ζ : Fin 0 → ℝ, expG L ζ = 1 := fun ζ => by
          rw [Subsingleton.elim ζ 0, expG, map_zero, NormedSpace.exp_zero]
        cases left <;> simp [h1]
      have hsub : segIcc t0 dt (n0 + (r + 1)) ⊆ Set.Ici 0 := fun t ht => le_trans ht0 (le_trans (le_max_left _ _) ht.1)
      exact ode_unique_on_Icc hreg (le_trans ht0 (le_max_left _ _)) (hrun.2 _ hlt_s).2.1
        (fun t ht i j => (hχ.2 t (hsub ht) i j).mono hsub) hupd0
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop t0] with t ht
  set n := ⌊t / dt⌋₊
  have hn_ge : n0 ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right ht (le_of_lt hdt))
  have ht_seg : t ∈ segIcc t0 dt n :=
    ⟨max_le ht ((le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg (le_trans ht0 ht) (le_of_lt hdt)))),
     le_of_lt ((div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t / dt)))⟩
  have heq : piecewiseRun xs dt t = χ t := hseg_eq n hn_ge t ht_seg
  rw [heq]; unfold invErrDist invError
  have hu := (hG.2.1 _ (hχ.1 t (le_trans ht0 ht))).1
  cases left <;> simp [mul_nonsing_inv _ hu, nonsing_inv_mul _ hu, frob_eq_zero.mpr rfl]

lemma tendsto_zero_of_block_decay {N d : ℕ} (left : Bool)
    {G : Set (Matrix (Fin N) (Fin N) ℝ)} (hG : IsMatrixLieGroup G)
    {L : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ}
    {χ : ℝ → Matrix (Fin N) (Fin N) ℝ} (hχG : ∀ t, 0 ≤ t → χ t ∈ G)
    {Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {xs : ℕ → ℝ → Matrix (Fin N) (Fin N) ℝ}
    {t0 dt Cexp εwork Cscale θ : ℝ} {B : ℕ}
    (ht0 : 0 ≤ t0) (hdt : 0 < dt) (hCexp : 0 < Cexp) (hB_pos : 0 < B)
    (hεwork_le1 : εwork ≤ 1) (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1)
    (hexp_lip : ∀ ξ : Fin d → ℝ, ‖ξ‖ < 1 → frob (expG L ξ - 1) ≤ Cexp * ‖ξ‖)
    (hBlock : ∀ q : ℕ, ∃ x : ℕ → Fin d → ℝ,
      (∀ n ∈ Set.Icc ⌊t0 / dt⌋₊ (⌊t0 / dt⌋₊ + q * B), ∀ t ∈ segIcc t0 dt n,
        xs n t = perturbed left L (χ t) (Phi (max t0 ((n : ℝ) * dt)) t *ᵥ x n) ∧
        ‖Phi (max t0 ((n : ℝ) * dt)) t *ᵥ x n‖ < εwork) ∧
      ∀ j < q, ∀ n ∈ Set.Icc (⌊t0 / dt⌋₊ + 1 + j * B) (⌊t0 / dt⌋₊ + (j + 1) * B), ∀ t ∈ segIcc t0 dt n,
        ‖Phi (max t0 ((n : ℝ) * dt)) t *ᵥ x n‖ ≤ Cscale * θ ^ j) :
    Tendsto (fun t => invErrDist left (χ t) (piecewiseRun xs dt t)) atTop (𝓝 0) := by
  set n0 := ⌊t0 / dt⌋₊
  have hn0_lt : t0 < ((n0 : ℝ) + 1) * dt := (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t0 / dt))
  have hbound_ev : ∀ᶠ t in atTop,
      invErrDist left (χ t) (piecewiseRun xs dt t) ≤ (Cexp * Cscale) * θ ^ ((⌊t / dt⌋₊ - (n0 + 1)) / B) := by
    filter_upwards [Filter.eventually_ge_atTop (((n0 + 1 : ℕ) : ℝ) * dt)] with t ht
    set n := ⌊t / dt⌋₊
    have hn_ge : n0 + 1 ≤ n := Nat.le_floor ((le_div_iff₀ hdt).mpr ht)
    set j := (n - (n0 + 1)) / B
    obtain ⟨x, hx_pref, hx_decay⟩ := hBlock (j + 1)
    have hmul : j * B ≤ n - (n0 + 1) := Nat.div_mul_le_self (n - (n0 + 1)) B
    have hn_lo : n0 + 1 + j * B ≤ n := by omega
    have hn_hi : n ≤ n0 + (j + 1) * B := by
      have h1 : n - (n0 + 1) < (j + 1) * B := by
        have h2 := Nat.lt_div_mul_add (a := n - (n0 + 1)) hB_pos
        dsimp [j]; rw [Nat.add_mul, one_mul]; exact h2
      omega
    have ht_nn : 0 ≤ t := le_trans (by positivity) ht
    have ht_seg : t ∈ segIcc t0 dt n := by
      refine ⟨max_le ?_ ((le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht_nn (le_of_lt hdt)))),
        le_of_lt ((div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t / dt)))⟩
      have h1 : t0 < ((n0 + 1 : ℕ) : ℝ) * dt := by push_cast; exact hn0_lt
      exact le_of_lt (lt_of_lt_of_le h1 ht)
    have ⟨hpert, hsm⟩ := hx_pref n ⟨by omega, by omega⟩ t ht_seg
    have hdec := hx_decay j (Nat.lt_succ_self j) n ⟨hn_lo, hn_hi⟩ t ht_seg
    set ξt := Phi (max t0 ((n : ℝ) * dt)) t *ᵥ x n
    have hχt_u := (hG.2.1 (χ t) (hχG t ht_nn)).1
    have hinv_eq : invError left (χ t) (piecewiseRun xs dt t) = expG L ξt := by
      change invError left (χ t) (xs n t) = expG L ξt
      rw [hpert]; unfold invError perturbed; cases left <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [Matrix.mul_assoc, mul_nonsing_inv _ hχt_u, Matrix.mul_one]
      · rw [← Matrix.mul_assoc, nonsing_inv_mul _ hχt_u, Matrix.one_mul]
    have hξt_lt1 : ‖ξt‖ < 1 := lt_of_lt_of_le hsm hεwork_le1
    unfold invErrDist
    rw [hinv_eq]
    calc frob (expG L ξt - 1) ≤ Cexp * ‖ξt‖ := hexp_lip ξt hξt_lt1
      _ ≤ Cexp * (Cscale * θ ^ j) := mul_le_mul_of_nonneg_left hdec (le_of_lt hCexp)
      _ = (Cexp * Cscale) * θ ^ j := by ring
  have hidx_tend : Tendsto (fun t : ℝ => (⌊t / dt⌋₊ - (n0 + 1)) / B) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K_idx
    refine ⟨(((n0 + 1 + K_idx * B : ℕ) : ℝ)) * dt, fun t ht => ?_⟩
    have h1 : n0 + 1 + K_idx * B ≤ ⌊t / dt⌋₊ := Nat.le_floor ((le_div_iff₀ hdt).mpr ht)
    have h2 : K_idx * B ≤ ⌊t / dt⌋₊ - (n0 + 1) := by omega
    calc K_idx = (K_idx * B) / B := (Nat.mul_div_cancel K_idx hB_pos).symm
      _ ≤ (⌊t / dt⌋₊ - (n0 + 1)) / B := Nat.div_le_div_right h2
  have hpow_tend : Tendsto (fun t : ℝ => (Cexp * Cscale) * θ ^ ((⌊t / dt⌋₊ - (n0 + 1)) / B)) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt).comp hidx_tend
    simpa [mul_zero] using h0.const_mul (Cexp * Cscale)
  exact squeeze_zero' (Eventually.of_forall fun t => frob_nonneg _) hbound_ev hpow_tend

end MainIEKFProof

open InvariantEKF MainIEKFProof

theorem solution {N d K : ℕ} {U : Type*} (left : Bool)
    (G : Set (Matrix (Fin N) (Fin N) ℝ)) (hG : IsMatrixLieGroup G)
    (L : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ) (hL : IsLieAlgebraCoords G L)
    (f : U → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) (hf : IsGroupAffine G f)
    (u : ℝ → U) (hreg : IsLocLipschitzField (fun t => f (u t)))
    (hcomplete : ∀ a ∈ G, ∃ χ, IsTrajectory G f u (Set.Ici 0) χ ∧ χ 0 = a)
    (A : U → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ t, 0 ≤ t → IsLinearization L (errField left f (u t)) (A (u t)))
    (dvec : Fin K → Fin N → ℝ) (dt : ℝ) (hdt : 0 < dt)
    (Qhat : ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (Nhat : ℕ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin K × Fin N) (Fin K × Fin N) ℝ)
    (hQ : ∀ t X, (Qhat t X).PosSemidef) (hN : ∀ n X, (Nhat n X).PosSemidef)
    (χ : ℝ → Matrix (Fin N) (Fin N) ℝ) (hχ : IsTrajectory G f u (Set.Ici 0) χ)
    (Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ) (hPhi : IsTransitionMatrix (fun t => A (u t)) Phi)
    (α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c : ℝ) (M : ℕ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) (hM : 1 ≤ M)
    (hDP : DeystPriceConditions dt Phi (fun s => Qhat s (χ s)) (obsH left L dvec)
      (fun n => Nhat n (χ ((n : ℝ) * dt))) α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ M)
    (hbdd : BoundedTransition dt Phi c)
    (hcomp : TuningComparable left L χ dt Qhat Nhat)
    (P0 : Matrix (Fin d) (Fin d) ℝ) (hP0 : P0.PosDef) :
    ∃ ε > 0, ∀ t0 : ℝ, 0 ≤ t0 → ∀ χhat0 ∈ G,
      ∀ (xs : ℕ → ℝ → Matrix (Fin N) (Fin N) ℝ) (Ps : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ),
        IsIEKFRun left L f u A dvec dt Qhat Nhat χ t0 χhat0 P0 xs Ps →
        invErrDist left (χ t0) χhat0 < ε →
        Tendsto (fun t => invErrDist left (χ t) (piecewiseRun xs dt t)) atTop (𝓝 0) := by
  -- Invoke Child 1 (Lie chart + BCH + innovation linearization)
  obtain ⟨⟨rG, Clog, Cexp, hrG, hClog, hCexp, hlog_chart, hexp_lip⟩, hupd_all⟩ :=
    InvariantEKF.lie_chart_bch_update left G hG L hL dvec
  -- Handle d = 0 separately (discrete G around 1 ⇒ exact zero error)
  by_cases hd0 : d = 0
  · subst hd0
    exact iekf_stable_dim_zero left G hG L f u hreg A dvec dt hdt Qhat Nhat χ hχ P0 hrG hlog_chart
  -- Main case: d > 0!
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have hc1 : 1 ≤ c := boundedTransition_one_le hd hdt hPhi hbdd
  have hc0 : 0 < c := by linarith
  -- Invoke Child 2 (uniform finite-horizon Riccati bounds)
  obtain ⟨γmin, γmax, hγmin, hγmax, hRic_bounds⟩ :=
    InvariantEKF.riccati_finite_horizon_bounds (fun t => A (u t)) Phi hPhi (obsH left L dvec)
      (fun s => Qhat s (χ s)) (fun n => Nhat n (χ ((n : ℝ) * dt))) (fun s => hQ s (χ s))
      dt hdt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M hα₁ hα₂ hβ₁ hβ₂ hδ₁ hδ₂ hδ₃ hM hDP hbdd P0 hP0
  -- Invoke Child 3 ((M+1)-step linear Lyapunov contraction)
  obtain ⟨ρ, hρ_nn, hρ_lt, hBlock_contract⟩ :=
    InvariantEKF.kalman_block_lyapunov_contraction (fun t => A (u t)) Phi hPhi (obsH left L dvec)
      (fun s => Qhat s (χ s)) (fun n => Nhat n (χ ((n : ℝ) * dt)))
      dt hdt α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c M hα₁ hα₂ hβ₁ hβ₂ hδ₁ hδ₂ hδ₃ hM hDP hbdd
      γmin γmax hγmin hγmax
  -- Uniform gain bound ML and update remainder rupd, Cr
  set H := obsH left L dvec
  set ML : ℝ := Real.sqrt ((K * N : ℕ) : ℝ) * γmax * frob H / (δ₃ / 2) + 1
  have hML : 0 < ML := by have := frob_nonneg H; positivity
  obtain ⟨rupd, Cr, hrupd, hCr, hupd⟩ := hupd_all ML hML
  -- TuningComparable with κ = 2
  obtain ⟨ε₂, hε₂, hcomp2⟩ := hcomp 2 (by norm_num)
  -- Explicit block contraction constants (all independent of t0!)
  set B : ℕ := M + 1
  have hB_pos : 0 < B := Nat.succ_pos M
  set εwork : ℝ := min (min ε₂ rupd) 1
  have hεwork : 0 < εwork := lt_min (lt_min hε₂ hrupd) one_pos
  set sρ : ℝ := Real.sqrt ρ
  have hsρ_nn : 0 ≤ sρ := Real.sqrt_nonneg ρ
  have hsρ_lt : sρ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ_nn hρ_lt
  set θ : ℝ := (1 + sρ) / 2
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; linarith only [hsρ_nn]
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith only [hsρ_lt]
  have hθ_gt : sρ < θ := by dsimp [θ]; linarith only [hsρ_lt]
  set sγm : ℝ := Real.sqrt γmin
  set sγM : ℝ := Real.sqrt γmax
  set sc : ℝ := Real.sqrt c
  set sd : ℝ := Real.sqrt (d : ℝ)
  have hsγm : 0 < sγm := Real.sqrt_pos.mpr hγmin
  have hsγM : 0 < sγM := Real.sqrt_pos.mpr hγmax
  have hsc : 0 < sc := Real.sqrt_pos.mpr hc0
  have hsd : 0 < sd := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  set C1 : ℝ := sγm⁻¹ * sd * Cr * c * γmax
  have hC1 : 0 < C1 := by positivity
  set pow2B : ℝ := (2 : ℝ) ^ B
  have hpow2B : 0 < pow2B := by positivity
  set CB : ℝ := (B : ℝ) * C1 * pow2B ^ 2
  have hCB : 0 < CB := by positivity
  set R : ℝ := min (min (εwork / (2 * sc * sγM * pow2B)) (1 / (C1 * pow2B))) ((1 - sρ) / (2 * CB))
  have hR : 0 < R := lt_min (lt_min (by positivity) (by positivity)) (div_pos (by linarith) (by positivity))
  have hR1 : sc * sγM * pow2B * R < εwork := by
    have hle : R ≤ εwork / (2 * sc * sγM * pow2B) := le_trans (min_le_left _ _) (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ sc * sγM * pow2B)
    have hcalc : sc * sγM * pow2B * (εwork / (2 * sc * sγM * pow2B)) = εwork / 2 := by
      field_simp [ne_of_gt hsc, ne_of_gt hsγM, ne_of_gt hpow2B]
    linarith
  have hR2 : C1 * (pow2B * R) ≤ 1 := by
    have hle : R ≤ 1 / (C1 * pow2B) := le_trans (min_le_left _ _) (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ C1 * pow2B)
    have hcalc : C1 * pow2B * (1 / (C1 * pow2B)) = 1 := by field_simp [ne_of_gt hC1, ne_of_gt hpow2B]
    linarith
  have hR3 : sρ + CB * R ≤ θ := by
    have hle : R ≤ (1 - sρ) / (2 * CB) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hCB)
    have hcalc : CB * ((1 - sρ) / (2 * CB)) = (1 - sρ) / 2 := by field_simp [ne_of_gt hCB]
    dsimp [θ]; linarith
  set ε : ℝ := min rG (min (R * sγm / (2 * sd * Clog)) (εwork / (2 * sc * sd * Clog)))
  have hε : 0 < ε := lt_min hrG (lt_min (by positivity) (by positivity))
  refine ⟨ε, hε, fun t0 ht0 χhat0 hχhat0 xs Ps hrun hdist => ?_⟩
  set n0 := ⌊t0 / dt⌋₊
  have hn0_le : (n0 : ℝ) * dt ≤ t0 := (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht0 (le_of_lt hdt)))
  have hn0_lt : t0 < ((n0 : ℝ) + 1) * dt := (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t0 / dt))
  have ha_ge : ∀ n : ℕ, n0 ≤ n → t0 < ((n : ℝ) + 1) * dt := fun n hn => by
    have : (n0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; nlinarith
  have ha_le_b : ∀ n : ℕ, n0 ≤ n → max t0 ((n : ℝ) * dt) ≤ ((n : ℝ) + 1) * dt :=
    fun n hn => max_le (le_of_lt (ha_ge n hn)) (by linarith)
  have ha_eq : ∀ n : ℕ, n0 + 1 ≤ n → max t0 ((n : ℝ) * dt) = (n : ℝ) * dt := fun n hn => by
    apply max_eq_right
    have h1 : (n0 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hn0_lt, h1, hdt]
  have ha_nonneg : ∀ n : ℕ, 0 ≤ max t0 ((n : ℝ) * dt) := fun _ => le_trans ht0 (le_max_left _ _)
  -- Initial log-error ξ0 from Child 1
  have hη0_G : invError left (χ t0) χhat0 ∈ G := by
    have hχt0 := hχ.1 t0 ht0
    unfold invError; cases left <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hG.2.2.1 _ hχhat0 _ (hG.2.1 _ hχt0).2
    · exact hG.2.2.1 _ (hG.2.1 _ hχt0).2 _ hχhat0
  obtain ⟨ξ0, hξ0_eq, hξ0_norm⟩ := hlog_chart _ hη0_G (lt_of_lt_of_le hdist (min_le_left _ _))
  have hξ0_lt_eps : ‖ξ0‖ < Clog * ε :=
    lt_of_le_of_lt hξ0_norm (mul_lt_mul_of_pos_left hdist hClog)
  set Ppost : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k => Ps k (max t0 ((k : ℝ) * dt))
  set W : ℕ → (Fin d → ℝ) → ℝ := fun k v => Real.sqrt (v ⬝ᵥ ((Ppost k)⁻¹ *ᵥ v))
  -- Helper 1: Riccati bounds from any finite prefix of small segments [n0, m]
  have hRic_of_prefix : ∀ (m : ℕ), n0 ≤ m → ∀ (x : ℕ → Fin d → ℝ),
      (∀ n ∈ Set.Icc n0 m, ∀ t ∈ segIcc t0 dt n,
        xs n t = perturbed left L (χ t) (Phi (max t0 ((n : ℝ) * dt)) t *ᵥ x n) ∧
        ‖Phi (max t0 ((n : ℝ) * dt)) t *ᵥ x n‖ < εwork) →
      (∀ k ∈ Set.Icc n0 (m + 1), (Ppost k).PosDef ∧
        LoewnerLE (γmin • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ppost k) ∧
        LoewnerLE (Ppost k) (γmax • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
      (∀ n ∈ Set.Icc n0 m, ∀ t ∈ segIcc t0 dt n, (Ps n t).PosDef ∧
        LoewnerLE (γmin • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ps n t) ∧
        LoewnerLE (Ps n t) (γmax • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    intro m hm x hx
    apply hRic_bounds t0 ht0 m hm (fun n t => Qhat t (xs n t))
      (fun k => Nhat k (xs (k - 1) ((k : ℝ) * dt))) Ps
    · have hric := hrun.1
      intro n hn
      have h1 := hric n hn
      have hcast : (((n + 1 : ℕ) : ℝ) * dt) = ((n : ℝ) + 1) * dt := by push_cast; ring
      simpa [hcast] using h1
    · intro n hn t ht
      obtain ⟨hpert, hsm⟩ := hx n hn t ht
      have ht_nn : 0 ≤ t := le_trans (ha_nonneg n) ht.1
      have hcomp_t := (hcomp2 _ (lt_of_lt_of_le hsm (le_trans (min_le_left _ _) (min_le_left _ _)))).1 t ht_nn
      rw [hpert]
      exact ⟨hQ t _, hcomp_t.1, hcomp_t.2⟩
    · intro n hn
      have hb_mem : ((n : ℝ) + 1) * dt ∈ segIcc t0 dt n := ⟨ha_le_b n hn.1, le_rfl⟩
      obtain ⟨hpert, hsm⟩ := hx n hn _ hb_mem
      have hcast : (((n + 1 : ℕ) : ℝ) * dt) = ((n : ℝ) + 1) * dt := by push_cast; ring
      have hcomp_n := (hcomp2 _ (lt_of_lt_of_le hsm (le_trans (min_le_left _ _) (min_le_left _ _)))).2 (n + 1) (by omega)
      simp only [Nat.add_sub_cancel, hcast]
      rw [hpert]
      simpa [hcast] using hcomp_n
  -- Helper 2: W_k equivalence with Euclidean and sup norms when γmin • 1 ⪯ Ppost k ⪯ γmax • 1
  have hW_bds : ∀ (k : ℕ), (Ppost k).PosDef →
      LoewnerLE (γmin • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ppost k) →
      LoewnerLE (Ppost k) (γmax • (1 : Matrix (Fin d) (Fin d) ℝ)) →
      ∀ v : Fin d → ℝ,
        eucNorm v ≤ sγM * W k v ∧ W k v ≤ sγm⁻¹ * eucNorm v ∧
        ‖v‖ ≤ sγM * W k v ∧ W k v ≤ sγm⁻¹ * sd * ‖v‖ := fun k hpd hlo hhi v =>
    lyap_sqrt_bounds hγmin hγmax hpd hlo hhi v
  -- Helper 3: Single step at segment m (propagation + Kalman update + quadratic remainder)
  have hOneStep : ∀ (m : ℕ), n0 ≤ m → ∀ (x : ℕ → Fin d → ℝ),
      (∀ n ∈ Set.Icc n0 m, ∀ t ∈ segIcc t0 dt n,
        xs n t = perturbed left L (χ t) (Phi (max t0 ((n : ℝ) * dt)) t *ᵥ x n) ∧
        ‖Phi (max t0 ((n : ℝ) * dt)) t *ᵥ x n‖ < εwork) →
      let a := max t0 ((m : ℝ) * dt)
      let b := ((m : ℝ) + 1) * dt
      let Lm := kalmanGain (Ps m b) H (Nhat (m + 1) (xs m b))
      let ξpre := Phi a b *ᵥ x m
      (∀ u : Fin d → ℝ, W (m + 1) ((1 - Lm * H) *ᵥ (Phi a b *ᵥ u)) ≤ W m u) ∧
      ∃ xnext : Fin d → ℝ,
        invError left (χ (((m + 1 : ℕ) : ℝ) * dt)) (xs (m + 1) (((m + 1 : ℕ) : ℝ) * dt)) = expG L xnext ∧
        W (m + 1) (xnext - (1 - Lm * H) *ᵥ ξpre) ≤ C1 * (W m (x m)) ^ 2 := by
    intro m hm x hx a b Lm ξpre
    have ⟨hPpost_bds, hPseg_bds⟩ := hRic_of_prefix m hm x hx
    have hPm_bds := hPpost_bds m ⟨hm, by omega⟩
    have hPm1_bds := hPpost_bds (m + 1) ⟨by omega, le_rfl⟩
    have hb_mem : b ∈ segIcc t0 dt m := ⟨ha_le_b m hm, le_rfl⟩
    have hPb_bds := hPseg_bds m ⟨hm, le_rfl⟩ b hb_mem
    have hcast_b : (((m + 1 : ℕ) : ℝ) * dt) = b := by dsimp [b]; push_cast; ring
    have hmax_m1 : max t0 (((m + 1 : ℕ) : ℝ) * dt) = b := by rw [ha_eq (m + 1) (by omega), hcast_b]
    have ⟨hpert_b, hsm_b⟩ := hx m ⟨hm, le_rfl⟩ b hb_mem
    have hN_lo : LoewnerLE ((δ₃ / 2) • (1 : Matrix (Fin K × Fin N) (Fin K × Fin N) ℝ)) (Nhat (m + 1) (xs m b)) := by
      have h1 := loewnerLE_smul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (hDP.2.2.1 (m + 1) (by omega))
      rw [smul_smul, show (2 : ℝ)⁻¹ * δ₃ = δ₃ / 2 by ring] at h1
      dsimp only at h1
      have h2 := (hcomp2 _ (lt_of_lt_of_le hsm_b (le_trans (min_le_left _ _) (min_le_left _ _)))).2 (m + 1) (by omega)
      rw [hpert_b]; rw [hcast_b] at h1 h2
      exact loewnerLE_trans h1 h2.1
    have hN_pd : (Nhat (m + 1) (xs m b)).PosDef := posDef_of_loewnerLE_smul_one (by positivity) hN_lo
    have hric_m := hrun.1 m (ha_ge m hm)
    have hPplus_eq : Ppost (m + 1) = (1 - Lm * H) * Ps m b := by
      dsimp [Ppost, Lm, b]; rw [hmax_m1]; exact hric_m.2.2
    have hmono : ∀ u : Fin d → ℝ, W (m + 1) ((1 - Lm * H) *ᵥ (Phi a b *ᵥ u)) ≤ W m u := fun u => by
      apply Real.sqrt_le_sqrt
      exact single_step_lyap_mono hPhi (ha_le_b m hm) hric_m.2.1 (fun t _ => hQ t _)
        hPm_bds.1 hPb_bds.1 H hN_pd hPm1_bds.1 hPplus_eq u
    refine ⟨hmono, ?_⟩
    have hML_le : frob Lm ≤ ML := by
      have h1 := frob_kalmanGain_le hPb_bds.1 hγmax hPb_bds.2.2 H (by positivity) hN_lo
      dsimp [ML]; linarith only [h1]
    have hχb_G : χ b ∈ G := hχ.1 b (le_trans (ha_nonneg m) (ha_le_b m hm))
    have hξpre_lt : ‖ξpre‖ < rupd := lt_of_lt_of_le hsm_b (le_trans (min_le_left _ _) (min_le_right _ _))
    obtain ⟨xnext, hxnext_eq, hxnext_err⟩ := hupd (χ b) hχb_G ξpre hξpre_lt Lm hML_le
    refine ⟨xnext, ?_, ?_⟩
    · rw [hcast_b, (hrun.2 m (ha_ge m hm)).2.2]
      simpa only [b, Lm, ξpre, hpert_b] using hxnext_eq
    · have hWm_euc := (hW_bds m hPm_bds.1 hPm_bds.2.1 hPm_bds.2.2 (x m)).1
      have hWm1_norm := (hW_bds (m + 1) hPm1_bds.1 hPm1_bds.2.1 hPm1_bds.2.2 (xnext - (1 - Lm * H) *ᵥ ξpre)).2.2.2
      have ha_in : a ∈ Set.Icc ((m : ℝ) * dt) b := ⟨le_max_right _ _, ha_le_b m hm⟩
      have hb_in : b ∈ Set.Icc ((m : ℝ) * dt) b := ⟨by linarith, le_rfl⟩
      have hξpre_norm : ‖ξpre‖ ≤ sc * sγM * W m (x m) := by
        calc ‖ξpre‖ ≤ eucNorm ξpre := norm_le_eucNorm _
          _ ≤ sc * eucNorm (x m) := boundedTransition_step_eucNorm (le_of_lt hc0) hbdd m ha_in hb_in (x m)
          _ ≤ sc * (sγM * W m (x m)) := mul_le_mul_of_nonneg_left hWm_euc (le_of_lt hsc)
          _ = sc * sγM * W m (x m) := by ring
      have hξpre_sq : ‖ξpre‖ ^ 2 ≤ c * γmax * (W m (x m)) ^ 2 := by
        calc ‖ξpre‖ ^ 2 ≤ (sc * sγM * W m (x m)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hξpre_norm 2
          _ = sc ^ 2 * sγM ^ 2 * (W m (x m)) ^ 2 := by ring
          _ = c * γmax * (W m (x m)) ^ 2 := by
              rw [Real.sq_sqrt (le_of_lt hc0), Real.sq_sqrt (le_of_lt hγmax)]
      calc W (m + 1) (xnext - (1 - Lm * H) *ᵥ ξpre)
          ≤ sγm⁻¹ * sd * ‖xnext - (1 - Lm * H) *ᵥ ξpre‖ := hWm1_norm
        _ ≤ sγm⁻¹ * sd * (Cr * ‖ξpre‖ ^ 2) := mul_le_mul_of_nonneg_left hxnext_err (by positivity)
        _ ≤ sγm⁻¹ * sd * (Cr * (c * γmax * (W m (x m)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξpre_sq (le_of_lt hCr)) (by positivity)
        _ = C1 * (W m (x m)) ^ 2 := by dsimp [C1]; ring
  -- Step 0: Propagate segment n0 and perform the first discrete update to reach n0 + 1 with W (n0 + 1) ξ1 ≤ R
  have hseg0_prop : ∀ t ∈ segIcc t0 dt n0,
      xs n0 t = perturbed left L (χ t) (Phi (max t0 ((n0 : ℝ) * dt)) t *ᵥ ξ0) ∧
      ‖Phi (max t0 ((n0 : ℝ) * dt)) t *ᵥ ξ0‖ < εwork := by
    have hmax0 : max t0 ((n0 : ℝ) * dt) = t0 := max_eq_left hn0_le
    have hrun0 := hrun.2 n0 hn0_lt
    have hinit0 : invError left (χ (max t0 ((n0 : ℝ) * dt))) (xs n0 (max t0 ((n0 : ℝ) * dt))) = expG L ξ0 := by
      rw [hmax0, hrun0.1 hn0_le, hξ0_eq]
    have hprop0 := segment_log_linear_propagation left G hG L hL f hf u hreg hcomplete A hA χ hχ
      Phi hPhi (ha_nonneg n0) (xs n0) hrun0.2.1 ξ0 hinit0
    intro t ht
    refine ⟨(hprop0 t ht).2.2, ?_⟩
    have ha_in : max t0 ((n0 : ℝ) * dt) ∈ Set.Icc ((n0 : ℝ) * dt) (((n0 : ℝ) + 1) * dt) :=
      ⟨le_max_right _ _, ha_le_b n0 le_rfl⟩
    have ht_in : t ∈ Set.Icc ((n0 : ℝ) * dt) (((n0 : ℝ) + 1) * dt) :=
      ⟨le_trans (le_max_right _ _) ht.1, ht.2⟩
    have hle_eps : ε ≤ εwork / (2 * sc * sd * Clog) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hcalc : sc * sd * (Clog * (εwork / (2 * sc * sd * Clog))) = εwork / 2 := by
      field_simp [ne_of_gt hsc, ne_of_gt hsd, ne_of_gt hClog]
    calc ‖Phi (max t0 ((n0 : ℝ) * dt)) t *ᵥ ξ0‖
        ≤ eucNorm (Phi (max t0 ((n0 : ℝ) * dt)) t *ᵥ ξ0) := norm_le_eucNorm _
      _ ≤ sc * eucNorm ξ0 := boundedTransition_step_eucNorm (le_of_lt hc0) hbdd n0 ha_in ht_in ξ0
      _ ≤ sc * (sd * ‖ξ0‖) := mul_le_mul_of_nonneg_left (eucNorm_le_sqrt_card_mul_norm ξ0) (le_of_lt hsc)
      _ < sc * (sd * (Clog * ε)) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hξ0_lt_eps hsd) hsc
      _ ≤ sc * sd * (Clog * (εwork / (2 * sc * sd * Clog))) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_eps (le_of_lt hClog)) (by positivity)
      _ = εwork / 2 := hcalc
      _ < εwork := half_lt_self hεwork
  have hx0_pref : ∀ n ∈ Set.Icc n0 n0, ∀ t ∈ segIcc t0 dt n,
      xs n t = perturbed left L (χ t) (Phi (max t0 ((n : ℝ) * dt)) t *ᵥ (fun _ => ξ0) n) ∧
      ‖Phi (max t0 ((n : ℝ) * dt)) t *ᵥ (fun _ => ξ0) n‖ < εwork := fun n hn t ht => by
    have : n = n0 := le_antisymm hn.2 hn.1; subst this; exact hseg0_prop t ht
  have ⟨hP0_bds_all, _⟩ := hRic_of_prefix n0 le_rfl (fun _ => ξ0) hx0_pref
  have hP0_bds := hP0_bds_all n0 ⟨le_rfl, by omega⟩
  have hP1_bds := hP0_bds_all (n0 + 1) ⟨by omega, le_rfl⟩
  have hW0_le : W n0 ξ0 ≤ R / 2 := by
    have h1 := (hW_bds n0 hP0_bds.1 hP0_bds.2.1 hP0_bds.2.2 ξ0).2.2.2
    have hle_eps : ε ≤ R * sγm / (2 * sd * Clog) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hcalc : sγm⁻¹ * sd * (Clog * (R * sγm / (2 * sd * Clog))) = R / 2 := by
      field_simp [ne_of_gt hsγm, ne_of_gt hsd, ne_of_gt hClog]
    calc W n0 ξ0 ≤ sγm⁻¹ * sd * ‖ξ0‖ := h1
      _ ≤ sγm⁻¹ * sd * (Clog * ε) := mul_le_mul_of_nonneg_left (le_of_lt hξ0_lt_eps) (by positivity)
      _ ≤ sγm⁻¹ * sd * (Clog * (R * sγm / (2 * sd * Clog))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_eps (le_of_lt hClog)) (by positivity)
      _ = R / 2 := hcalc
  obtain ⟨hmono0, ξ1, hξ1_eq, hξ1_err⟩ := hOneStep n0 le_rfl (fun _ => ξ0) hx0_pref
  have hW1_le : W (n0 + 1) ξ1 ≤ R := by
    set a0 := max t0 ((n0 : ℝ) * dt)
    set b0 := ((n0 : ℝ) + 1) * dt
    set L0 := kalmanGain (Ps n0 b0) H (Nhat (n0 + 1) (xs n0 b0))
    set vlin := (1 - L0 * H) *ᵥ (Phi a0 b0 *ᵥ ξ0)
    have htri : W (n0 + 1) ξ1 ≤ W (n0 + 1) vlin + W (n0 + 1) (ξ1 - vlin) := by
      have heq : ξ1 = vlin + (ξ1 - vlin) := by abel
      conv_lhs => rw [heq]
      exact quad_sqrt_add_le (posDef_posSemidef (posDef_inv hP1_bds.1)) vlin (ξ1 - vlin)
    have hpow2B_ge : (1 : ℝ) ≤ pow2B := one_le_pow₀ (by norm_num)
    have hC1R : C1 * R ≤ 1 := by
      have h1 : R ≤ pow2B * R := le_mul_of_one_le_left (le_of_lt hR) hpow2B_ge
      exact le_trans (mul_le_mul_of_nonneg_left h1 (le_of_lt hC1)) hR2
    have hW0_nn : 0 ≤ W n0 ξ0 := Real.sqrt_nonneg _
    have hsq_le : C1 * (W n0 ξ0) ^ 2 ≤ R / 2 := by
      calc C1 * (W n0 ξ0) ^ 2 ≤ C1 * (R / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW0_nn hW0_le 2) (le_of_lt hC1)
        _ = (C1 * R) * (R / 4) := by ring
        _ ≤ 1 * (R / 4) := mul_le_mul_of_nonneg_right hC1R (by positivity)
        _ ≤ R / 2 := by linarith only [hR]
    have hlin_le : W (n0 + 1) vlin ≤ W n0 ξ0 := hmono0 ξ0
    linarith only [htri, hlin_le, hW0_le, hξ1_err, hsq_le]
  -- Step 1: Block induction over q : ℕ on N_q = n0 + 1 + q * B
  have hBlock : ∀ q : ℕ, ∃ x : ℕ → Fin d → ℝ,
      (∀ n ∈ Set.Icc n0 (n0 + q * B), ∀ t ∈ segIcc t0 dt n,
        xs n t = perturbed left L (χ t) (Phi (max t0 ((n : ℝ) * dt)) t *ᵥ x n) ∧
        ‖Phi (max t0 ((n : ℝ) * dt)) t *ᵥ x n‖ < εwork) ∧
      invError left (χ (((n0 + 1 + q * B : ℕ) : ℝ) * dt))
        (xs (n0 + 1 + q * B) (((n0 + 1 + q * B : ℕ) : ℝ) * dt)) = expG L (x (n0 + 1 + q * B)) ∧
      W (n0 + 1 + q * B) (x (n0 + 1 + q * B)) ≤ θ ^ q * R ∧
      ∀ j < q, ∀ n ∈ Set.Icc (n0 + 1 + j * B) (n0 + (j + 1) * B), ∀ t ∈ segIcc t0 dt n,
        ‖Phi (max t0 ((n : ℝ) * dt)) t *ᵥ x n‖ ≤ sc * sγM * pow2B * (θ ^ j * R) := by
    intro q; induction q with
    | zero =>
      refine ⟨fun k => if k = n0 then ξ0 else ξ1, ?_, ?_, ?_, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
      · intro n hn t ht
        have : n = n0 := by have := hn.1; have := hn.2; omega
        subst this; simpa using hseg0_prop t ht
      · simpa [show n0 + 1 + 0 * B ≠ n0 by omega] using hξ1_eq
      · simpa [show n0 + 1 + 0 * B ≠ n0 by omega] using hW1_le
    | succ q ih =>
      obtain ⟨xq, hxq_pref, hxq_end, hxq_W, hxq_decay⟩ := ih
      set n1 := n0 + 1 + q * B
      set rq := θ ^ q * R
      have hrq_pos : 0 < rq := mul_pos (pow_pos (by dsimp [θ]; linarith only [hsρ_nn] : 0 < θ) q) hR
      have hrq_le_R : rq ≤ R := mul_le_of_le_one_left (le_of_lt hR) (pow_le_one₀ hθ_nn (le_of_lt hθ_lt))
      -- Linear trajectory z starting at z 0 = xq n1 over the block [n1, n1 + B]
      let Lstep : ℕ → Matrix (Fin d) (Fin K × Fin N) ℝ := fun r =>
        kalmanGain (Ps (n1 + r) ((((n1 + r : ℕ) : ℝ) + 1) * dt)) H
          (Nhat (n1 + r + 1) (xs (n1 + r) ((((n1 + r : ℕ) : ℝ) + 1) * dt)))
      let z : ℕ → Fin d → ℝ := fun r => Nat.rec (xq n1)
        (fun k zk => (1 - Lstep k * H) *ᵥ (Phi (((n1 + k : ℕ) : ℝ) * dt) ((((n1 + k : ℕ) : ℝ) + 1) * dt) *ᵥ zk)) r
      -- Inner induction on r ≤ B extending xq across n1, ..., n1 + r
      have hInner : ∀ r : ℕ, r ≤ B → ∃ xr : ℕ → Fin d → ℝ,
          (∀ k ≤ n1, xr k = xq k) ∧
          (∀ n ∈ Set.Icc n0 (n1 + r - 1), ∀ t ∈ segIcc t0 dt n,
            xs n t = perturbed left L (χ t) (Phi (max t0 ((n : ℝ) * dt)) t *ᵥ xr n) ∧
            ‖Phi (max t0 ((n : ℝ) * dt)) t *ᵥ xr n‖ < εwork) ∧
          (∀ n ∈ Set.Icc n1 (n1 + r - 1), ∀ t ∈ segIcc t0 dt n,
            ‖Phi (max t0 ((n : ℝ) * dt)) t *ᵥ xr n‖ ≤ sc * sγM * pow2B * rq) ∧
          invError left (χ (((n1 + r : ℕ) : ℝ) * dt)) (xs (n1 + r) (((n1 + r : ℕ) : ℝ) * dt)) = expG L (xr (n1 + r)) ∧
          W (n1 + r) (xr (n1 + r)) ≤ (2 : ℝ) ^ r * rq ∧
          W (n1 + r) (xr (n1 + r) - z r) ≤ (r : ℝ) * C1 * (pow2B * rq) ^ 2 := by
        intro r; induction r with
        | zero =>
          intro _
          refine ⟨xq, fun _ _ => rfl, ?_, ?_, hxq_end, by simpa using hxq_W, ?_⟩
          · intro n hn t ht
            exact hxq_pref n ⟨hn.1, by have := hn.2; omega⟩ t ht
          · intro n hn; have := hn.1; have := hn.2; omega
          · have h0 : xq n1 - z 0 = 0 := sub_self _
            simp [W, h0]
        | succ r ihr =>
          intro hrB
          obtain ⟨xr, hxr_eq, hxr_pref, hxr_blk, hxr_end, hxr_W, hxr_diff⟩ := ihr (by omega)
          set m := n1 + r
          have hm_ge : n0 + 1 ≤ m := by omega
          have hmax_m : max t0 ((m : ℝ) * dt) = (m : ℝ) * dt := ha_eq m hm_ge
          -- First get Ppost m bounds from hRic_of_prefix on [n0, m - 1]
          have ⟨hPm_all, _⟩ := hRic_of_prefix (m - 1) (by omega) xr (fun n hn t ht =>
            hxr_pref n ⟨hn.1, by have := hn.2; omega⟩ t ht)
          have hPm_bds := hPm_all m ⟨by omega, by omega⟩
          -- Propagate segment m using M5
          have hrun_m := hrun.2 m (ha_ge m (by omega))
          have hinit_m : invError left (χ (max t0 ((m : ℝ) * dt))) (xs m (max t0 ((m : ℝ) * dt))) = expG L (xr m) := by
            rw [hmax_m]; exact hxr_end
          have hprop_m := segment_log_linear_propagation left G hG L hL f hf u hreg hcomplete A hA χ hχ
            Phi hPhi (ha_nonneg m) (xs m) hrun_m.2.1 (xr m) hinit_m
          have h2r_le : (2 : ℝ) ^ r ≤ pow2B := by
            dsimp [pow2B]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hseg_m_bound : ∀ t ∈ segIcc t0 dt m,
              ‖Phi (max t0 ((m : ℝ) * dt)) t *ᵥ xr m‖ ≤ sc * sγM * pow2B * rq := fun t ht => by
            have ha_in : max t0 ((m : ℝ) * dt) ∈ Set.Icc ((m : ℝ) * dt) (((m : ℝ) + 1) * dt) :=
              ⟨le_max_right _ _, ha_le_b m (by omega)⟩
            have ht_in : t ∈ Set.Icc ((m : ℝ) * dt) (((m : ℝ) + 1) * dt) :=
              ⟨le_trans (le_max_right _ _) ht.1, ht.2⟩
            have hWeuc := (hW_bds m hPm_bds.1 hPm_bds.2.1 hPm_bds.2.2 (xr m)).1
            calc ‖Phi (max t0 ((m : ℝ) * dt)) t *ᵥ xr m‖
                ≤ eucNorm (Phi (max t0 ((m : ℝ) * dt)) t *ᵥ xr m) := norm_le_eucNorm _
              _ ≤ sc * eucNorm (xr m) := boundedTransition_step_eucNorm (le_of_lt hc0) hbdd m ha_in ht_in (xr m)
              _ ≤ sc * (sγM * W m (xr m)) := mul_le_mul_of_nonneg_left hWeuc (le_of_lt hsc)
              _ ≤ sc * (sγM * ((2 : ℝ) ^ r * rq)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxr_W (le_of_lt hsγM)) (le_of_lt hsc)
              _ ≤ sc * (sγM * (pow2B * rq)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2r_le (le_of_lt hrq_pos)) (le_of_lt hsγM)) (le_of_lt hsc)
              _ = sc * sγM * pow2B * rq := by ring
          have hseg_m_eps : ∀ t ∈ segIcc t0 dt m,
              xs m t = perturbed left L (χ t) (Phi (max t0 ((m : ℝ) * dt)) t *ᵥ xr m) ∧
              ‖Phi (max t0 ((m : ℝ) * dt)) t *ᵥ xr m‖ < εwork := fun t ht => by
            refine ⟨(hprop_m t ht).2.2, lt_of_le_of_lt (hseg_m_bound t ht) ?_⟩
            calc sc * sγM * pow2B * rq ≤ sc * sγM * pow2B * R :=
                  mul_le_mul_of_nonneg_left hrq_le_R (by positivity)
              _ < εwork := hR1
          -- Now xr is a valid prefix on [n0, m]
          have hxr_pref_m : ∀ n ∈ Set.Icc n0 m, ∀ t ∈ segIcc t0 dt n,
              xs n t = perturbed left L (χ t) (Phi (max t0 ((n : ℝ) * dt)) t *ᵥ xr n) ∧
              ‖Phi (max t0 ((n : ℝ) * dt)) t *ᵥ xr n‖ < εwork := fun n hn t ht => by
            by_cases hnm : n = m
            · subst hnm; exact hseg_m_eps t ht
            · exact hxr_pref n ⟨hn.1, by have := hn.2; omega⟩ t ht
          have ⟨hPm1_all, _⟩ := hRic_of_prefix m (by omega) xr hxr_pref_m
          have hPm1_bds := hPm1_all (m + 1) ⟨by omega, le_rfl⟩
          obtain ⟨hmono_m, xnext, hxnext_eq, hxnext_err⟩ := hOneStep m (by omega) xr hxr_pref_m
          -- Define updated prefix xr1 agreeing with xr for k ≤ m and taking xnext at m + 1
          set xr1 : ℕ → Fin d → ℝ := fun k => if k = m + 1 then xnext else xr k
          have hxr1_le : ∀ k ≤ m, xr1 k = xr k := fun k hk => by dsimp [xr1]; rw [if_neg (by omega)]
          have hxr1_m1 : xr1 (m + 1) = xnext := by dsimp [xr1]; rw [if_pos rfl]
          set Lm := kalmanGain (Ps m (((m : ℝ) + 1) * dt)) H (Nhat (m + 1) (xs m (((m : ℝ) + 1) * dt)))
          set ξpre := Phi (max t0 ((m : ℝ) * dt)) (((m : ℝ) + 1) * dt) *ᵥ xr m
          have hW_err_le : W (m + 1) (xnext - (1 - Lm * H) *ᵥ ξpre) ≤ C1 * (2 ^ r * rq) ^ 2 := by
            have hWnn : 0 ≤ W m (xr m) := Real.sqrt_nonneg _
            exact le_trans hxnext_err (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWnn hxr_W 2) (le_of_lt hC1))
          have hW_xnext : W (m + 1) xnext ≤ (2 : ℝ) ^ (r + 1) * rq := by
            have htri : W (m + 1) xnext ≤ W (m + 1) ((1 - Lm * H) *ᵥ ξpre) + W (m + 1) (xnext - (1 - Lm * H) *ᵥ ξpre) := by
              have heq : xnext = (1 - Lm * H) *ᵥ ξpre + (xnext - (1 - Lm * H) *ᵥ ξpre) := by abel
              conv_lhs => rw [heq]
              exact quad_sqrt_add_le (posDef_posSemidef (posDef_inv hPm1_bds.1)) _ _
            have hlin := hmono_m (xr m)
            have hC1_2r : C1 * ((2 : ℝ) ^ r * rq) ≤ 1 :=
              le_trans (mul_le_mul_of_nonneg_left (mul_le_mul h2r_le hrq_le_R (le_of_lt hrq_pos) (le_of_lt hpow2B)) (le_of_lt hC1)) hR2
            have hquad_le : C1 * ((2 : ℝ) ^ r * rq) ^ 2 ≤ (2 : ℝ) ^ r * rq := by
              calc C1 * ((2 : ℝ) ^ r * rq) ^ 2 = (C1 * ((2 : ℝ) ^ r * rq)) * ((2 : ℝ) ^ r * rq) := by ring
                _ ≤ 1 * ((2 : ℝ) ^ r * rq) := mul_le_mul_of_nonneg_right hC1_2r (by positivity)
                _ = (2 : ℝ) ^ r * rq := one_mul _
            rw [pow_succ]; linarith only [htri, hlin, hxr_W, hW_err_le, hquad_le]
          have hW_diff : W (m + 1) (xnext - z (r + 1)) ≤ ((r + 1 : ℕ) : ℝ) * C1 * (pow2B * rq) ^ 2 := by
            have hz_succ : z (r + 1) = (1 - Lm * H) *ᵥ (Phi (max t0 ((m : ℝ) * dt)) (((m : ℝ) + 1) * dt) *ᵥ z r) := by
              dsimp [z, Lstep, Lm]; rw [hmax_m]
            have hdecomp : xnext - z (r + 1) =
                (1 - Lm * H) *ᵥ (Phi (max t0 ((m : ℝ) * dt)) (((m : ℝ) + 1) * dt) *ᵥ (xr m - z r)) +
                (xnext - (1 - Lm * H) *ᵥ ξpre) := by
              rw [hz_succ]; simp only [ξpre, mulVec_sub]; abel
            have htri : W (m + 1) (xnext - z (r + 1)) ≤
                W (m + 1) ((1 - Lm * H) *ᵥ (Phi (max t0 ((m : ℝ) * dt)) (((m : ℝ) + 1) * dt) *ᵥ (xr m - z r))) +
                W (m + 1) (xnext - (1 - Lm * H) *ᵥ ξpre) := by
              rw [hdecomp]; exact quad_sqrt_add_le (posDef_posSemidef (posDef_inv hPm1_bds.1)) _ _
            have hlin := hmono_m (xr m - z r)
            have hpow_le : (2 : ℝ) ^ r * rq ≤ pow2B * rq := mul_le_mul_of_nonneg_right h2r_le (le_of_lt hrq_pos)
            have hsq_le : C1 * ((2 : ℝ) ^ r * rq) ^ 2 ≤ C1 * (pow2B * rq) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpow_le 2) (le_of_lt hC1)
            have hcast_r : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
            rw [hcast_r]; linarith only [htri, hlin, hxr_diff, hW_err_le, hsq_le]
          have hm1_eq : n1 + (r + 1) = m + 1 := by omega
          have hm1_sub : n1 + (r + 1) - 1 = m := by omega
          refine ⟨xr1, fun k hk => by rw [hxr1_le k (by omega), hxr_eq k hk], ?_, ?_, ?_, ?_, ?_⟩
          · intro n hn t ht
            rw [hm1_sub] at hn
            rw [hxr1_le n hn.2]; exact hxr_pref_m n hn t ht
          · intro n hn t ht
            rw [hm1_sub] at hn
            rw [hxr1_le n hn.2]
            by_cases hnm : n = m
            · subst hnm; exact hseg_m_bound t ht
            · exact hxr_blk n ⟨hn.1, by have := hn.2; omega⟩ t ht
          · rw [hm1_eq, hxr1_m1]; exact hxnext_eq
          · rw [hm1_eq, hxr1_m1]; exact hW_xnext
          · rw [hm1_eq, hxr1_m1]; exact hW_diff
      -- Instantiate hInner at r = B and apply Child 3 (hBlock_contract)!
      obtain ⟨xB, hxB_eq, hxB_pref, hxB_blk, hxB_end, _, hxB_diff⟩ := hInner B le_rfl
      have hNB_sub : n1 + B - 1 = n0 + (q + 1) * B := by dsimp [n1]; rw [Nat.add_mul, one_mul]; omega
      have hNB_eq : n1 + B = n0 + 1 + (q + 1) * B := by dsimp [n1]; rw [Nat.add_mul, one_mul]; omega
      have hB_pref : ∀ n ∈ Set.Icc n0 (n0 + (q + 1) * B), ∀ t ∈ segIcc t0 dt n,
          xs n t = perturbed left L (χ t) (Phi (max t0 ((n : ℝ) * dt)) t *ᵥ xB n) ∧
          ‖Phi (max t0 ((n : ℝ) * dt)) t *ᵥ xB n‖ < εwork := by
        rw [← hNB_sub]; exact hxB_pref
      have ⟨hPB_post, hPB_seg⟩ := hRic_of_prefix (n0 + (q + 1) * B) (by omega) xB hB_pref
      -- Apply Child 3 (`hBlock_contract`) to `n1` on `[n1, n1 + M]`!
      have hContr : (z B) ⬝ᵥ ((Ppost (n1 + B))⁻¹ *ᵥ (z B)) ≤ ρ * ((z 0) ⬝ᵥ ((Ppost n1)⁻¹ *ᵥ (z 0))) := by
        have hbc := (hBlock_contract t0 ht0 P0 hP0 (fun n t => Qhat t (xs n t))
          (fun k => Nhat k (xs (k - 1) ((k : ℝ) * dt))) Ps
          (by
            intro n hn
            have hcast : (((n + 1 : ℕ) : ℝ) * dt) = ((n : ℝ) + 1) * dt := by push_cast; ring
            simpa [hcast] using hrun.1 n hn)
          n1 (by omega)
          (fun n hn t ht => by
            have hn_mem : n ∈ Set.Icc n0 (n0 + (q + 1) * B) := ⟨by have := hn.1; omega, by have := hn.2; dsimp [B] at hNB_sub; omega⟩
            obtain ⟨hpert, hsm⟩ := hB_pref n hn_mem t ht
            have hcomp_t := (hcomp2 _ (lt_of_lt_of_le hsm (le_trans (min_le_left _ _) (min_le_left _ _)))).1 t (le_trans (ha_nonneg n) ht.1)
            rw [hpert]; exact ⟨hQ t _, hcomp_t.1, hcomp_t.2⟩)
          (fun n hn => by
            have hn_mem : n ∈ Set.Icc n0 (n0 + (q + 1) * B) := ⟨by have := hn.1; omega, by have := hn.2; dsimp [B] at hNB_sub; omega⟩
            have hb_mem : ((n : ℝ) + 1) * dt ∈ segIcc t0 dt n := ⟨ha_le_b n hn_mem.1, le_rfl⟩
            obtain ⟨hpert, hsm⟩ := hB_pref n hn_mem _ hb_mem
            have hcast : (((n + 1 : ℕ) : ℝ) * dt) = ((n : ℝ) + 1) * dt := by push_cast; ring
            have hcomp_n := (hcomp2 _ (lt_of_lt_of_le hsm (le_trans (min_le_left _ _) (min_le_left _ _)))).2 (n + 1) (by omega)
            simp only [Nat.add_sub_cancel, hcast]; rw [hpert]; simpa [hcast] using hcomp_n)
          (fun k hk =>
            hPB_post k ⟨by have := hk.1; omega, by have := hk.2; dsimp [B] at hNB_eq; omega⟩)
          (fun n hn =>
            hPB_seg n ⟨by have := hn.1; omega, by have := hn.2; dsimp [B] at hNB_sub; omega⟩ (((n : ℝ) + 1) * dt)
              ⟨ha_le_b n (by have := hn.1; omega), le_rfl⟩)).2
        let y : ℕ → Fin d → ℝ := fun j => z (j - n1)
        have hy_rec : ∀ j ∈ Set.Icc n1 (n1 + M),
            y (j + 1) = (1 - kalmanGain (Ps j (((j : ℝ) + 1) * dt)) H
              (Nhat (j + 1) (xs (j + 1 - 1) ((((j + 1 : ℕ) : ℝ)) * dt))) * H) *ᵥ
              (Phi (max t0 ((j : ℝ) * dt)) (((j : ℝ) + 1) * dt) *ᵥ y j) := by
          intro j hj
          have hj1 : n1 ≤ j := hj.1
          have hsub : j + 1 - n1 = (j - n1) + 1 := by omega
          have hadd : n1 + (j - n1) = j := by omega
          have hcast : (((j + 1 : ℕ) : ℝ) * dt) = ((j : ℝ) + 1) * dt := by push_cast; ring
          have hmaxj : max t0 ((j : ℝ) * dt) = (j : ℝ) * dt := ha_eq j (by omega)
          have hstep_z : z ((j - n1) + 1) = (1 - Lstep (j - n1) * H) *ᵥ
              (Phi (((n1 + (j - n1) : ℕ) : ℝ) * dt) ((((n1 + (j - n1) : ℕ) : ℝ) + 1) * dt) *ᵥ z (j - n1)) := rfl
          dsimp only [y]
          rw [hsub, hstep_z, Nat.add_sub_cancel, hcast, hmaxj]
          dsimp only [Lstep]
          rw [hadd]
        have hbc_y := hbc y hy_rec
        have hsubB : n1 + M + 1 - n1 = B := by dsimp [B]; omega
        have hsub0 : n1 - n1 = 0 := Nat.sub_self n1
        have haddB : n1 + M + 1 = n1 + B := by dsimp [B]; omega
        dsimp [y, Ppost] at hbc_y ⊢
        rwa [hsubB, hsub0, haddB] at hbc_y
      have hWzB : W (n1 + B) (z B) ≤ sρ * rq := by
        calc W (n1 + B) (z B) = Real.sqrt ((z B) ⬝ᵥ ((Ppost (n1 + B))⁻¹ *ᵥ (z B))) := rfl
          _ ≤ Real.sqrt (ρ * ((z 0) ⬝ᵥ ((Ppost n1)⁻¹ *ᵥ (z 0)))) := Real.sqrt_le_sqrt hContr
          _ = sρ * W n1 (xq n1) := by rw [Real.sqrt_mul hρ_nn]; rfl
          _ ≤ sρ * rq := mul_le_mul_of_nonneg_left hxq_W hsρ_nn
      have hWxB_final : W (n1 + B) (xB (n1 + B)) ≤ θ ^ (q + 1) * R := by
        have hP_NB := hPB_post (n1 + B) ⟨by omega, by omega⟩
        have htri : W (n1 + B) (xB (n1 + B)) ≤ W (n1 + B) (z B) + W (n1 + B) (xB (n1 + B) - z B) := by
          have heq : xB (n1 + B) = z B + (xB (n1 + B) - z B) := by abel
          conv_lhs => rw [heq]
          exact quad_sqrt_add_le (posDef_posSemidef (posDef_inv hP_NB.1)) _ _
        have hdiff_CB : (B : ℝ) * C1 * (pow2B * rq) ^ 2 = CB * rq ^ 2 := by dsimp [CB]; ring
        have hCB_le : CB * rq ^ 2 ≤ CB * R * rq := by
          calc CB * rq ^ 2 = (CB * rq) * rq := by ring
            _ ≤ (CB * R) * rq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrq_le_R (le_of_lt hCB)) (le_of_lt hrq_pos)
            _ = CB * R * rq := by ring
        calc W (n1 + B) (xB (n1 + B))
            ≤ sρ * rq + CB * R * rq := by linarith only [htri, hxB_diff, hdiff_CB, hWzB, hCB_le]
          _ = (sρ + CB * R) * rq := by ring
          _ ≤ θ * rq := mul_le_mul_of_nonneg_right hR3 (le_of_lt hrq_pos)
          _ = θ ^ (q + 1) * R := by dsimp [rq]; rw [pow_succ]; ring
      refine ⟨xB, hB_pref, ?_, ?_, ?_⟩
      · rw [← hNB_eq]; exact hxB_end
      · rw [← hNB_eq]; exact hWxB_final
      · intro j hj n hn t ht
        by_cases hjq : j = q
        · subst hjq
          exact hxB_blk n ⟨hn.1, by have := hn.2; omega⟩ t ht
        · have hj_lt : j < q := by omega
          have hn_le : n ≤ n1 := by
            have h1 : (j + 1) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
            have h2 := hn.2; dsimp [n1]; omega
          rw [hxB_eq n hn_le]
          exact hxq_decay j hj_lt n hn t ht
  -- Step 2: Conclude Tendsto (fun t => invErrDist left (χ t) (piecewiseRun xs dt t)) atTop (𝓝 0)
  exact tendsto_zero_of_block_decay left hG (fun t ht => hχ.1 t ht) ht0 hdt hCexp hB_pos
    (min_le_right _ _) hθ_nn hθ_lt hexp_lip (fun q => by
      obtain ⟨x, hp, _, _, hd⟩ := hBlock q
      exact ⟨x, hp, fun j hj n hn t ht => by
        have h := hd j hj n hn t ht
        calc ‖Phi (max t0 ((n : ℝ) * dt)) t *ᵥ x n‖ ≤ sc * sγM * pow2B * (θ ^ j * R) := h
          _ = (sc * sγM * pow2B * R) * θ ^ j := by ring⟩)
