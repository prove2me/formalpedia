-- Prove2me | solution 1 for InvariantEKF.kalman_block_lyapunov_contraction
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T18:34:38.88906+00:00
-- url     : https://prove2.me/submissions/67a0b2fa-a29a-49f9-8eda-979d75dd2d90

import Mathlib
import Definitions.hex_68.hex_7e.Def_InvariantEKF_Basic

open MeasureTheory Matrix Filter Topology

noncomputable section

namespace BlockLyapProof

open InvariantEKF

/-! ### Minimal Matrix, Loewner, and Transition Utilities -/

def eucNormSq {d : ℕ} (x : Fin d → ℝ) : ℝ := x ⬝ᵥ x

lemma eucNormSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ eucNormSq x := by
  unfold eucNormSq dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma frob_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (frob A) ^ 2 = ∑ i, ∑ j, A i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma mulVec_eucNormSq_le_frob_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (frob A) ^ 2 * (x ⬝ᵥ x) := by
  rw [frob_sq]
  unfold dotProduct
  calc ∑ i : m, (A *ᵥ x) i * (A *ᵥ x) i
      = ∑ i : m, (∑ j : n, A i j * x j) ^ 2 := by
        congr 1; ext i; simp [mulVec, dotProduct, sq]
    _ ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * (∑ j : n, x j * x j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun j => A i j) x
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * ∑ j : n, x j * x j := by rw [← Finset.sum_mul]

lemma isHermitian_iff_transpose_eq {m : Type*} {A : Matrix m m ℝ} :
    A.IsHermitian ↔ Aᵀ = A := by
  simp [IsHermitian, conjTranspose]
  constructor <;> intro h <;> ext i j <;> simpa using congr_fun (congr_fun h i) j

lemma posSemidef_iff_real {m : Type*} [Fintype m] {A : Matrix m m ℝ} :
    A.PosSemidef ↔ Aᵀ = A ∧ ∀ x : m → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, isHermitian_iff_transpose_eq]; simp [star_trivial]

lemma posDef_iff_real {m : Type*} [Fintype m] {A : Matrix m m ℝ} :
    A.PosDef ↔ Aᵀ = A ∧ ∀ x : m → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, isHermitian_iff_transpose_eq]; simp [star_trivial]

lemma posDef_posSemidef {m : Type*} [Fintype m] {A : Matrix m m ℝ} (hA : A.PosDef) :
    A.PosSemidef := by
  rw [posSemidef_iff_real]; rw [posDef_iff_real] at hA
  exact ⟨hA.1, fun x => if hx : x = 0 then by simp [hx] else le_of_lt (hA.2 x hx)⟩

lemma loewnerLE_iff {m : Type*} [Fintype m] {A B : Matrix m m ℝ} :
    LoewnerLE A B ↔ (B - A)ᵀ = B - A ∧ ∀ x : m → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  rw [LoewnerLE, posSemidef_iff_real]
  constructor
  · rintro ⟨hT, hq⟩; refine ⟨hT, fun x => ?_⟩
    have hx := hq x; rw [sub_mulVec, dotProduct_sub] at hx; linarith
  · rintro ⟨hT, hq⟩; refine ⟨hT, fun x => ?_⟩
    rw [sub_mulVec, dotProduct_sub]; linarith [hq x]

lemma loewnerLE_trans {m : Type*} [Fintype m] {A B C : Matrix m m ℝ}
    (h1 : LoewnerLE A B) (h2 : LoewnerLE B C) : LoewnerLE A C := by
  rw [loewnerLE_iff] at h1 h2 ⊢
  refine ⟨?_, fun x => le_trans (h1.2 x) (h2.2 x)⟩
  have hca : C - A = (C - B) + (B - A) := by abel
  rw [hca, transpose_add, h2.1, h1.1]

lemma loewnerLE_add {m : Type*} [Fintype m] {A B C D : Matrix m m ℝ}
    (h1 : LoewnerLE A B) (h2 : LoewnerLE C D) : LoewnerLE (A + C) (B + D) := by
  rw [loewnerLE_iff] at h1 h2 ⊢
  refine ⟨?_, fun x => by simp only [add_mulVec, dotProduct_add]; linarith [h1.2 x, h2.2 x]⟩
  have hbd : (B + D) - (A + C) = (B - A) + (D - C) := by abel
  rw [hbd, transpose_add, h1.1, h2.1]

lemma loewnerLE_smul {m : Type*} [Fintype m] {A B : Matrix m m ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : LoewnerLE A B) : LoewnerLE (c • A) (c • B) := by
  rw [loewnerLE_iff] at h ⊢
  exact ⟨by rw [← smul_sub, transpose_smul, h.1],
    fun x => by simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h.2 x) hc⟩

lemma quad_conj {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℝ) (M : Matrix m n ℝ)
    (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * A * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (A *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec]

lemma loewnerLE_conj {m n : Type*} [Fintype m] [Fintype n] {A B : Matrix m m ℝ}
    (h : LoewnerLE A B) (M : Matrix m n ℝ) : LoewnerLE (Mᵀ * A * M) (Mᵀ * B * M) := by
  rw [loewnerLE_iff] at h ⊢
  refine ⟨?_, fun x => by rw [quad_conj, quad_conj]; exact h.2 (M *ᵥ x)⟩
  have : Mᵀ * B * M - Mᵀ * A * M = Mᵀ * (B - A) * M := by simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [this, transpose_mul, transpose_mul, transpose_transpose, h.1, Matrix.mul_assoc]

lemma loewnerLE_conj' {m n : Type*} [Fintype m] [Fintype n] {A B : Matrix m m ℝ}
    (h : LoewnerLE A B) (M : Matrix n m ℝ) : LoewnerLE (M * A * Mᵀ) (M * B * Mᵀ) := by
  simpa [transpose_transpose] using loewnerLE_conj h Mᵀ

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

lemma posDef_isUnit_det {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.PosDef) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := (posDef_iff_real.mp hA).2 v hv_ne
  rw [hv, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

lemma posDef_inv {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.PosDef) : A⁻¹.PosDef := by
  have hu := posDef_isUnit_det hA
  rw [posDef_iff_real]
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

lemma posDef_add_posSemidef {m : Type*} [Fintype m] {A B : Matrix m m ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  rw [posDef_iff_real] at hA ⊢; rw [posSemidef_iff_real] at hB
  exact ⟨by rw [transpose_add, hA.1, hB.1], fun x hx => by
    rw [add_mulVec, dotProduct_add]; linarith [hA.2 x hx, hB.2 x]⟩

lemma dotProduct_symm_mulVec {m : Type*} [Fintype m] {A : Matrix m m ℝ} (hA : Aᵀ = A)
    (x y : m → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, hA, dotProduct_comm]

lemma loewnerLE_inv_anti {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hle : LoewnerLE A B) : LoewnerLE B⁻¹ A⁻¹ := by
  have huA := posDef_isUnit_det hA; have huB := posDef_isUnit_det hB
  have hsymA := (posDef_iff_real.mp hA).1
  rw [loewnerLE_iff]
  refine ⟨by rw [transpose_sub, (posDef_iff_real.mp (posDef_inv hA)).1,
      (posDef_iff_real.mp (posDef_inv hB)).1], fun x => ?_⟩
  set z := B⁻¹ *ᵥ x
  set w := A⁻¹ *ᵥ x - z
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
      hdot, dotProduct_comm (A⁻¹ *ᵥ x) x, dotProduct_comm z x]
    ring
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
          dotProduct_symm_mulVec hsym y x]
        simp only [smul_eq_mul]; ring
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
        dotProduct_symm_mulVec hsym y x]
      simp only [smul_eq_mul]; ring
    rw [hexp] at hpos
    have hcalc : (x ⬝ᵥ (M *ᵥ x) + 2 * t * (x ⬝ᵥ (M *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (M *ᵥ y))) *
        (y ⬝ᵥ (M *ᵥ y)) = (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) - (x ⬝ᵥ (M *ᵥ y)) ^ 2 := by
      dsimp [t]; field_simp; ring
    have hmul := mul_nonneg hpos (le_of_lt hy_pos)
    linarith

lemma posSemidef_mulVec_sq_le {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} {C : ℝ}
    (hA : A.PosSemidef) (hC : 0 ≤ C) (hle : LoewnerLE A (C • (1 : Matrix m m ℝ))) (v : m → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ C * (v ⬝ᵥ (A *ᵥ v)) ∧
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
      have hmul := mul_le_mul_of_nonneg_right h1 hqnn; nlinarith
  exact ⟨hfirst, by calc _ ≤ C * (v ⬝ᵥ (A *ᵥ v)) := hfirst
    _ ≤ C * (C * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left h2 hC
    _ = C ^ 2 * (v ⬝ᵥ v) := by ring⟩

/-- Cauchy-Schwarz for finite sums in a `PosSemidef` quadratic form:
`(∑ i ∈ s, u i)ᵀ M (∑ i ∈ s, u i) ≤ s.card * ∑ i ∈ s, (u i)ᵀ M (u i)`. -/
lemma quad_sum_le_card_mul_sum {m α : Type*} [Fintype m] [DecidableEq α]
    {M : Matrix m m ℝ} (hM : M.PosSemidef)
    (s : Finset α) (u : α → m → ℝ) :
    (∑ i ∈ s, u i) ⬝ᵥ (M *ᵥ (∑ i ∈ s, u i)) ≤ (s.card : ℝ) * ∑ i ∈ s, u i ⬝ᵥ (M *ᵥ u i) := by
  have hsym := (posSemidef_iff_real.mp hM).1
  have hq := (posSemidef_iff_real.mp hM).2
  have hbilin : ∀ (x y : m → ℝ), 2 * (x ⬝ᵥ (M *ᵥ y)) ≤ x ⬝ᵥ (M *ᵥ x) + y ⬝ᵥ (M *ᵥ y) := by
    intro x y
    have hnn := hq (x - y)
    have hexp : (x - y) ⬝ᵥ (M *ᵥ (x - y)) =
        x ⬝ᵥ (M *ᵥ x) - 2 * (x ⬝ᵥ (M *ᵥ y)) + y ⬝ᵥ (M *ᵥ y) := by
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_symm_mulVec hsym y x]
      ring
    linarith
  -- Expand LHS = ∑ i ∈ s, ∑ j ∈ s, u i ⬝ᵥ M *ᵥ u j
  have hexp : (∑ i ∈ s, u i) ⬝ᵥ (M *ᵥ (∑ i ∈ s, u i)) =
      ∑ i ∈ s, ∑ j ∈ s, u i ⬝ᵥ (M *ᵥ u j) := by
    have hmv : M *ᵥ (∑ i ∈ s, u i) = ∑ i ∈ s, M *ᵥ u i := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]
    rw [hmv]
    have hdot_l : ∀ (s' : Finset α) (v : m → ℝ), (∑ i ∈ s', u i) ⬝ᵥ v = ∑ i ∈ s', u i ⬝ᵥ v := fun s' v => by
      induction s' using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_dotProduct, ih]
    have hdot_r : ∀ (s' : Finset α) (w : m → ℝ), w ⬝ᵥ (∑ j ∈ s', M *ᵥ u j) = ∑ j ∈ s', w ⬝ᵥ (M *ᵥ u j) := fun s' w => by
      induction s' using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dotProduct_add, ih]
    rw [hdot_l]; congr 1; ext i; exact hdot_r s (u i)
  rw [hexp]
  have h2 : 2 * (∑ i ∈ s, ∑ j ∈ s, u i ⬝ᵥ (M *ᵥ u j)) ≤
      ∑ i ∈ s, ∑ j ∈ s, (u i ⬝ᵥ (M *ᵥ u i) + u j ⬝ᵥ (M *ᵥ u j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hbilin (u i) (u j)
  have hsum_rhs : ∑ i ∈ s, ∑ j ∈ s, (u i ⬝ᵥ (M *ᵥ u i) + u j ⬝ᵥ (M *ᵥ u j)) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, u i ⬝ᵥ (M *ᵥ u i)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]; ring
  linarith

/-! ### Transition Matrix & Propagation Monotonicity (ZERO Integrals!) -/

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
            rw [mul_nonsing_inv _ hu, nonsing_inv_mul _ hs_u, mul_one, one_mul]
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
              rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hball x hx)), mul_one]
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
    rw [(hPhi t0).1, inv_one, one_mul] at hconst
    calc Y r = (Phi t0 r * (Phi t0 r)⁻¹) * Y r := by
          rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hball r hr)), one_mul]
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
              rw [mul_nonsing_inv _ (hunit t x), mul_one]
          _ = 0 := by simp
      rwa [hzero] at hmul
    have hconst : (Phi t u)⁻¹ * Phi s u = (Phi t t)⁻¹ * Phi s t := by
      ext i j
      exact is_const_of_deriv_eq_zero (fun x => (hZ0 x i j).differentiableAt)
        (fun x => (hZ0 x i j).deriv) u t
    rw [(hPhi t).1, inv_one, one_mul] at hconst
    calc Phi t u * Phi s t = Phi t u * ((Phi t u)⁻¹ * Phi s u) := by rw [hconst]
      _ = (Phi t u * (Phi t u)⁻¹) * Phi s u := by rw [Matrix.mul_assoc]
      _ = Phi s u := by rw [mul_nonsing_inv _ (hunit t u), one_mul]
  exact ⟨hunit, hcocycle, fun s t => Matrix.inv_eq_right_inv (by rw [hcocycle t s t, (hPhi t).1])⟩

/-- Zero-integral propagation monotonicity: if `dP/dt = A P + P Aᵀ + Q` with `Q ⪰ 0` on `[a, b]`
and `P a ≻ 0`, `P b ≻ 0`, then `(Phi a b *ᵥ u)ᵀ (P b)⁻¹ (Phi a b *ᵥ u) ≤ uᵀ (P a)⁻¹ u`! -/
lemma propagation_lyap_mono {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hPhi : IsTransitionMatrix A Phi)
    {P Q : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hP : ∀ t ∈ Set.Icc a b, HasMatDerivWithinAt P (A t * P t + P t * (A t)ᵀ + Q t) (Set.Icc a b) t)
    (hQ_psd : ∀ t ∈ Set.Icc a b, (Q t).PosSemidef)
    (hPa_pd : (P a).PosDef) (hPb_pd : (P b).PosDef) (u : Fin d → ℝ) :
    (Phi a b *ᵥ u) ⬝ᵥ ((P b)⁻¹ *ᵥ (Phi a b *ᵥ u)) ≤ u ⬝ᵥ ((P a)⁻¹ *ᵥ u) := by
  obtain ⟨hunit, hcocycle, hinv⟩ := transitionMatrix_props hPhi
  -- Z(s) = Phi s a * P s * (Phi s a)ᵀ has Z'(s) = Phi s a * Q s * (Phi s a)ᵀ ⪰ 0!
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
          _ = -(Phi s a * A s) := by rw [mul_nonsing_inv _ (hunit a s), mul_one, hinv a s]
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
  -- Show LoewnerLE (P a) (Z b) by monotoneOn_of_deriv_nonneg on v ⬝ᵥ Z s *ᵥ v!
  have hPa_le_Zb : LoewnerLE (P a) (Z b) := by
    rw [loewnerLE_iff]
    have hsymPa := (posDef_iff_real.mp hPa_pd).1
    have hsymPb := (posDef_iff_real.mp hPb_pd).1
    refine ⟨by simp [Z, transpose_sub, transpose_mul, hsymPa, hsymPb, Matrix.mul_assoc], fun v => ?_⟩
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
    have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    simpa [fv, hZa] using hle
  -- Conjugate by Phi a b: Phi a b * P a * (Phi a b)ᵀ ⪯ P b
  have hconj : LoewnerLE (Phi a b * P a * (Phi a b)ᵀ) (P b) := by
    have h1 := loewnerLE_conj' hPa_le_Zb (Phi a b)
    have hZb_back : Phi a b * Z b * (Phi a b)ᵀ = P b := by
      have hc1 : Phi a b * Phi b a = 1 := by rw [hcocycle b a b, (hPhi b).1]
      have hc2 : (Phi b a)ᵀ * (Phi a b)ᵀ = 1 := by rw [← transpose_mul, hc1, transpose_one]
      calc _ = (Phi a b * Phi b a) * P b * ((Phi b a)ᵀ * (Phi a b)ᵀ) := by
            simp only [Z, Matrix.mul_assoc]
        _ = P b := by rw [hc1, hc2, one_mul, mul_one]
    rwa [hZb_back] at h1
  -- Invert both sides!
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
    have heq : v ⬝ᵥ ((Phi a b * P a * (Phi a b)ᵀ) *ᵥ v) =
        ((Phi a b)ᵀ *ᵥ v) ⬝ᵥ (P a *ᵥ ((Phi a b)ᵀ *ᵥ v)) := by
      simpa [transpose_transpose] using quad_conj (P a) (Phi a b)ᵀ v
    rwa [heq]
  have hA_inv : (Phi a b * P a * (Phi a b)ᵀ)⁻¹ = (Phi b a)ᵀ * (P a)⁻¹ * Phi b a := by
    apply Matrix.inv_eq_right_inv
    have hc1 : Phi a b * Phi b a = 1 := by rw [hcocycle b a b, (hPhi b).1]
    have hc2 : (Phi a b)ᵀ * (Phi b a)ᵀ = 1 := by rw [← transpose_mul, hcocycle a b a, (hPhi a).1, transpose_one]
    calc (Phi a b * P a * (Phi a b)ᵀ) * ((Phi b a)ᵀ * (P a)⁻¹ * Phi b a)
        = Phi a b * P a * ((Phi a b)ᵀ * (Phi b a)ᵀ) * (P a)⁻¹ * Phi b a := by simp only [Matrix.mul_assoc]
      _ = Phi a b * (P a * (P a)⁻¹) * Phi b a := by rw [hc2, mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ (posDef_isUnit_det hPa_pd), mul_one, hc1]
  have hinv_le := loewnerLE_inv_anti hA_pd hPb_pd hconj
  rw [hA_inv] at hinv_le
  have hq := (loewnerLE_iff.mp hinv_le).2 (Phi a b *ᵥ u)
  have hrhs : (Phi a b *ᵥ u) ⬝ᵥ (((Phi b a)ᵀ * (P a)⁻¹ * Phi b a) *ᵥ (Phi a b *ᵥ u)) =
      u ⬝ᵥ ((P a)⁻¹ *ᵥ u) := by
    rw [quad_conj, mulVec_mulVec, hcocycle a b a, (hPhi a).1, one_mulVec]
  rwa [hrhs] at hq

/-- Single Kalman measurement update Lyapunov identity (just the needed fields). -/
lemma kalman_update_lyap {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef)
    (H : Matrix ι (Fin d) ℝ) {Nn : Matrix ι ι ℝ} (hN : Nn.PosDef)
    (x : Fin d → ℝ) :
    let S := H * P * Hᵀ + Nn
    let L := kalmanGain P H Nn
    let Ppost := (1 - L * H) * P
    S.PosDef ∧
    ((1 - L * H) *ᵥ x) ⬝ᵥ (Ppost⁻¹ *ᵥ ((1 - L * H) *ᵥ x)) =
      x ⬝ᵥ (P⁻¹ *ᵥ x) - (H *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (H *ᵥ x)) := by
  intro S L Ppost
  have hP_sym := (posDef_iff_real.mp hP).1
  have huP := posDef_isUnit_det hP; have huN := posDef_isUnit_det hN
  have hHPH_psd : (H * P * Hᵀ).PosSemidef := by
    have h0 : LoewnerLE (0 : Matrix (Fin d) (Fin d) ℝ) P := by simpa [LoewnerLE] using posDef_posSemidef hP
    simpa [LoewnerLE] using loewnerLE_conj' h0 H
  have hS : S.PosDef := by have := posDef_add_posSemidef hN hHPH_psd; rwa [add_comm] at this
  have huS := posDef_isUnit_det hS
  have hPpost_eq : Ppost = P - P * Hᵀ * S⁻¹ * H * P := by
    simp only [Ppost, L, kalmanGain, S, Matrix.sub_mul, one_mul, Matrix.mul_assoc]
  have hInfo_mul : (P⁻¹ + Hᵀ * Nn⁻¹ * H) * Ppost = 1 := by
    rw [hPpost_eq, Matrix.add_mul]
    have hPP := nonsing_inv_mul _ huP; have hNN := nonsing_inv_mul _ huN
    have hSinv := mul_nonsing_inv _ huS
    have hterm1 : P⁻¹ * (P - P * Hᵀ * S⁻¹ * H * P) = 1 - Hᵀ * S⁻¹ * H * P := by
      rw [Matrix.mul_sub, hPP]; congr 1; simp only [← Matrix.mul_assoc, hPP, Matrix.one_mul]
    have hterm2 : Hᵀ * Nn⁻¹ * H * (P - P * Hᵀ * S⁻¹ * H * P) =
        Hᵀ * Nn⁻¹ * (1 - H * P * Hᵀ * S⁻¹) * H * P := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    have hmid : Hᵀ * S⁻¹ * H * P = Hᵀ * Nn⁻¹ * (Nn * S⁻¹) * H * P := by
      calc _ = Hᵀ * (1 * S⁻¹) * H * P := by rw [Matrix.one_mul]
        _ = Hᵀ * ((Nn⁻¹ * Nn) * S⁻¹) * H * P := by rw [hNN]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hterm1, hterm2, hmid]
    have hS_add : Nn * S⁻¹ + H * P * Hᵀ * S⁻¹ = 1 := by
      rw [← Matrix.add_mul, add_comm Nn (H * P * Hᵀ)]; exact hSinv
    have hsub0 : 1 - H * P * Hᵀ * S⁻¹ - Nn * S⁻¹ = 0 := by
      rw [sub_sub, add_comm (H * P * Hᵀ * S⁻¹) (Nn * S⁻¹), hS_add, sub_self]
    have hzero : -(Hᵀ * Nn⁻¹ * (Nn * S⁻¹) * H * P) +
        Hᵀ * Nn⁻¹ * (1 - H * P * Hᵀ * S⁻¹) * H * P = 0 := by
      calc _ = Hᵀ * Nn⁻¹ * (1 - H * P * Hᵀ * S⁻¹ - Nn * S⁻¹) * H * P := by
            simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        _ = 0 := by rw [hsub0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    calc 1 - Hᵀ * Nn⁻¹ * (Nn * S⁻¹) * H * P + Hᵀ * Nn⁻¹ * (1 - H * P * Hᵀ * S⁻¹) * H * P
        = 1 + (-(Hᵀ * Nn⁻¹ * (Nn * S⁻¹) * H * P) + Hᵀ * Nn⁻¹ * (1 - H * P * Hᵀ * S⁻¹) * H * P) := by abel
      _ = 1 := by rw [hzero, add_zero]
  have hInfo_pd : (P⁻¹ + Hᵀ * Nn⁻¹ * H).PosDef := by
    have h0 : LoewnerLE (0 : Matrix ι ι ℝ) Nn⁻¹ := by simpa [LoewnerLE] using posDef_posSemidef (posDef_inv hN)
    have hHNH : (Hᵀ * Nn⁻¹ * H).PosSemidef := by simpa [LoewnerLE] using loewnerLE_conj h0 H
    exact posDef_add_posSemidef (posDef_inv hP) hHNH
  have hPpost_pd : Ppost.PosDef := by
    rw [(Matrix.inv_eq_right_inv hInfo_mul).symm]; exact posDef_inv hInfo_pd
  have huPpost := posDef_isUnit_det hPpost_pd
  have hILH : 1 - L * H = Ppost * P⁻¹ := by
    calc 1 - L * H = (1 - L * H) * (P * P⁻¹) := by rw [mul_nonsing_inv _ huP, mul_one]
      _ = Ppost * P⁻¹ := by rw [← Matrix.mul_assoc]
  have hmat : (1 - L * H)ᵀ * Ppost⁻¹ * (1 - L * H) = P⁻¹ - Hᵀ * S⁻¹ * H := by
    have hstep1 : (1 - L * H)ᵀ * Ppost⁻¹ * (1 - L * H) = P⁻¹ * Ppost * P⁻¹ := by
      rw [hILH, transpose_mul, (posDef_iff_real.mp hPpost_pd).1, (posDef_iff_real.mp (posDef_inv hP)).1]
      calc P⁻¹ * Ppost * Ppost⁻¹ * (Ppost * P⁻¹)
          = P⁻¹ * (Ppost * Ppost⁻¹) * (Ppost * P⁻¹) := by simp only [Matrix.mul_assoc]
        _ = P⁻¹ * Ppost * P⁻¹ := by rw [mul_nonsing_inv _ huPpost, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [hstep1, hPpost_eq]
    have hPP1 := nonsing_inv_mul _ huP; have hPP2 := mul_nonsing_inv _ huP
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    calc P⁻¹ * P * P⁻¹ - P⁻¹ * (P * Hᵀ * S⁻¹ * H * P) * P⁻¹
        = P⁻¹ - (P⁻¹ * P) * Hᵀ * S⁻¹ * H * (P * P⁻¹) := by
          rw [hPP1, Matrix.one_mul]; congr 1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P⁻¹ P, hPP1]
      _ = P⁻¹ - Hᵀ * S⁻¹ * H := by
          rw [hPP1, hPP2, Matrix.one_mul, Matrix.mul_one]
  refine ⟨hS, ?_⟩
  calc ((1 - L * H) *ᵥ x) ⬝ᵥ (Ppost⁻¹ *ᵥ ((1 - L * H) *ᵥ x))
      = x ⬝ᵥ (((1 - L * H)ᵀ * Ppost⁻¹ * (1 - L * H)) *ᵥ x) := (quad_conj Ppost⁻¹ (1 - L * H) x).symm
    _ = x ⬝ᵥ ((P⁻¹ - Hᵀ * S⁻¹ * H) *ᵥ x) := by rw [hmat]
    _ = x ⬝ᵥ (P⁻¹ *ᵥ x) - x ⬝ᵥ ((Hᵀ * S⁻¹ * H) *ᵥ x) := by rw [sub_mulVec, dotProduct_sub]
    _ = x ⬝ᵥ (P⁻¹ *ᵥ x) - (H *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (H *ᵥ x)) := by rw [quad_conj S⁻¹ H x]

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

lemma boundedTransition_grid_mulVec {d : ℕ} {dt c : ℝ} (hdt : 0 < dt) (hc : 0 ≤ c)
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hPhi : IsTransitionMatrix A Phi) (hbdd : BoundedTransition dt Phi c)
    {i j : ℕ} (hij : i ≤ j) (v : Fin d → ℝ) :
    eucNormSq (Phi ((j : ℝ) * dt) ((i : ℝ) * dt) *ᵥ v) ≤ c ^ (j - i) * eucNormSq v := by
  obtain ⟨_, hcocycle, _⟩ := transitionMatrix_props hPhi
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij
  rw [Nat.add_sub_cancel_left]
  induction r generalizing v with
  | zero => simp [(hPhi _).1]
  | succ r ih =>
    have hstep1 : Phi (((i + (r + 1) : ℕ) : ℝ) * dt) ((i : ℝ) * dt) =
        Phi (((i + r : ℕ) : ℝ) * dt) ((i : ℝ) * dt) *
          Phi (((i + (r + 1) : ℕ) : ℝ) * dt) (((i + r : ℕ) : ℝ) * dt) := (hcocycle _ _ _).symm
    have hmem1 : (((i + (r + 1) : ℕ) : ℝ) * dt) ∈
        Set.Icc (((i + r : ℕ) : ℝ) * dt) ((((i + r : ℕ) : ℝ) + 1) * dt) := by
      push_cast; exact ⟨by nlinarith, by linarith⟩
    have hmem2 : (((i + r : ℕ) : ℝ) * dt) ∈
        Set.Icc (((i + r : ℕ) : ℝ) * dt) ((((i + r : ℕ) : ℝ) + 1) * dt) := ⟨le_rfl, by nlinarith⟩
    have hstep := (loewnerLE_iff.mp (hbdd (i + r) _ hmem1 _ hmem2)).2 v
    have hstep_sq : eucNormSq (Phi (((i + (r + 1) : ℕ) : ℝ) * dt) (((i + r : ℕ) : ℝ) * dt) *ᵥ v) ≤
        c * eucNormSq v := by
      have hl : v ⬝ᵥ (((Phi (((i + (r + 1) : ℕ) : ℝ) * dt) (((i + r : ℕ) : ℝ) * dt))ᵀ *
          Phi (((i + (r + 1) : ℕ) : ℝ) * dt) (((i + r : ℕ) : ℝ) * dt)) *ᵥ v) =
          eucNormSq (Phi (((i + (r + 1) : ℕ) : ℝ) * dt) (((i + r : ℕ) : ℝ) * dt) *ᵥ v) := by
        unfold eucNormSq; simpa [Matrix.mul_one] using
          quad_conj (1 : Matrix (Fin d) (Fin d) ℝ) _ v
      have hr : v ⬝ᵥ ((c • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v) = c * eucNormSq v := by
        simp [eucNormSq, smul_mulVec, one_mulVec, dotProduct_smul]
      rw [← hl, ← hr]; exact hstep
    rw [hstep1, ← mulVec_mulVec]
    calc _ ≤ c ^ r * eucNormSq (Phi (((i + (r + 1) : ℕ) : ℝ) * dt) (((i + r : ℕ) : ℝ) * dt) *ᵥ v) := ih _
      _ ≤ c ^ r * (c * eucNormSq v) := mul_le_mul_of_nonneg_left hstep_sq (pow_nonneg hc r)
      _ = c ^ (r + 1) * eucNormSq v := by rw [pow_succ]; ring

end BlockLyapProof

open InvariantEKF BlockLyapProof

theorem solution {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (Phi : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hPhi : IsTransitionMatrix A Phi) (H : Matrix ι (Fin d) ℝ)
    (Q_true : ℝ → Matrix (Fin d) (Fin d) ℝ) (N_true : ℕ → Matrix ι ι ℝ)
    (dt : ℝ) (hdt : 0 < dt)
    (α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ c : ℝ) (M : ℕ)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) (hM : 1 ≤ M)
    (hDP : DeystPriceConditions dt Phi Q_true H N_true α₁ α₂ β₁ β₂ δ₁ δ₂ δ₃ M)
    (hbdd : BoundedTransition dt Phi c)
    (γmin γmax : ℝ) (hγmin : 0 < γmin) (hγmax : 0 < γmax) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (t0 : ℝ), 0 ≤ t0 → ∀ (P0 : Matrix (Fin d) (Fin d) ℝ), P0.PosDef →
        ∀ (Q_est : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ) (N_est : ℕ → Matrix ι ι ℝ)
          (Ps : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ),
          IsRiccatiRun A H Q_est (fun n => N_est (n + 1)) dt t0 P0 Ps →
          ∀ (k : ℕ), ⌊t0 / dt⌋₊ ≤ k →
            (∀ j ∈ Set.Icc k (k + M), ∀ t ∈ segIcc t0 dt j,
              (Q_est j t).PosSemidef ∧
              LoewnerLE ((2 : ℝ)⁻¹ • Q_true t) (Q_est j t) ∧
              LoewnerLE (Q_est j t) ((2 : ℝ) • Q_true t)) →
            (∀ j ∈ Set.Icc k (k + M),
              LoewnerLE ((2 : ℝ)⁻¹ • N_true (j + 1)) (N_est (j + 1)) ∧
              LoewnerLE (N_est (j + 1)) ((2 : ℝ) • N_true (j + 1))) →
            (∀ j ∈ Set.Icc k (k + M + 1),
              (Ps j (max t0 ((j : ℝ) * dt))).PosDef ∧
              LoewnerLE (γmin • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ps j (max t0 ((j : ℝ) * dt))) ∧
              LoewnerLE (Ps j (max t0 ((j : ℝ) * dt))) (γmax • (1 : Matrix (Fin d) (Fin d) ℝ))) →
            (∀ j ∈ Set.Icc k (k + M),
              (Ps j (((j : ℝ) + 1) * dt)).PosDef ∧
              LoewnerLE (γmin • (1 : Matrix (Fin d) (Fin d) ℝ)) (Ps j (((j : ℝ) + 1) * dt)) ∧
              LoewnerLE (Ps j (((j : ℝ) + 1) * dt)) (γmax • (1 : Matrix (Fin d) (Fin d) ℝ))) →
            (∀ j ∈ Set.Icc k (k + M), ∀ u : Fin d → ℝ,
              let u' := (1 - kalmanGain (Ps j (((j : ℝ) + 1) * dt)) H (N_est (j + 1)) * H) *ᵥ
                (Phi (max t0 ((j : ℝ) * dt)) (((j : ℝ) + 1) * dt) *ᵥ u)
              u' ⬝ᵥ ((Ps (j + 1) (max t0 (((j + 1 : ℕ) : ℝ) * dt)))⁻¹ *ᵥ u') ≤
                u ⬝ᵥ ((Ps j (max t0 ((j : ℝ) * dt)))⁻¹ *ᵥ u)) ∧
            (∀ (y : ℕ → Fin d → ℝ),
              (∀ j ∈ Set.Icc k (k + M),
                y (j + 1) = (1 - kalmanGain (Ps j (((j : ℝ) + 1) * dt)) H (N_est (j + 1)) * H) *ᵥ
                  (Phi (max t0 ((j : ℝ) * dt)) (((j : ℝ) + 1) * dt) *ᵥ y j)) →
              y (k + M + 1) ⬝ᵥ ((Ps (k + M + 1) (max t0 (((k + M + 1 : ℕ) : ℝ) * dt)))⁻¹ *ᵥ y (k + M + 1)) ≤
                ρ * (y k ⬝ᵥ ((Ps k (max t0 ((k : ℝ) * dt)))⁻¹ *ᵥ y k))) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨0, le_rfl, one_pos, fun t0 _ P0 _ Q_est N_est Ps _ k _ _ _ _ _ => ?_⟩
    exact ⟨fun j _ u => by simp [Subsingleton.elim u 0], fun y _ => by simp [Subsingleton.elim (y _) 0]⟩
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have hc1 : 1 ≤ c := boundedTransition_one_le hd hdt hPhi hbdd
  have hc0 : 0 < c := by linarith
  -- Define explicit contraction constant ρ ∈ (0, 1)
  set CS : ℝ := 1 + 2 * γmax * (frob H) ^ 2 / δ₃
  have hCS : 0 < CS := by positivity
  set CL : ℝ := (2 / δ₃) * (frob H) ^ 2 * c ^ M * γmax ^ 2 * (frob H) ^ 2 * (2 / δ₃)
  have hCL : 0 ≤ CL := by positivity
  set Ctot : ℝ := ((M + 2 : ℕ) : ℝ) * (CS + ((M + 1 : ℕ) : ℝ) * CL)
  have hCtot : 0 < Ctot := by
    have h1 : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have h2 : 0 < CS + ((M + 1 : ℕ) : ℝ) * CL := by positivity
    exact mul_pos h1 h2
  set α_lyap : ℝ := β₁ * γmin / (2 * Ctot)
  have hα_lyap : 0 < α_lyap := by positivity
  set ρ : ℝ := (1 + α_lyap)⁻¹
  have hρ_nn : 0 ≤ ρ := inv_nonneg.mpr (by linarith)
  have hρ_lt : ρ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨ρ, hρ_nn, hρ_lt, fun t0 ht0 P0 _ Q_est N_est Ps hRic k hk hQ_comp hN_comp hPpost_b hPprior_b => ?_⟩
  obtain ⟨hunit, hcocycle, _⟩ := transitionMatrix_props hPhi
  have hn0_lt : t0 < ((⌊t0 / dt⌋₊ : ℝ) + 1) * dt :=
    (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t0 / dt))
  have ha_ge : ∀ n : ℕ, ⌊t0 / dt⌋₊ ≤ n → t0 < ((n : ℝ) + 1) * dt := fun n hn => by
    have : (⌊t0 / dt⌋₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; nlinarith
  have ha_le_b : ∀ n : ℕ, ⌊t0 / dt⌋₊ ≤ n → max t0 ((n : ℝ) * dt) ≤ ((n : ℝ) + 1) * dt :=
    fun n hn => max_le (le_of_lt (ha_ge n hn)) (by linarith)
  have ha_eq : ∀ n : ℕ, ⌊t0 / dt⌋₊ + 1 ≤ n → max t0 ((n : ℝ) * dt) = (n : ℝ) * dt := fun n hn => by
    apply max_eq_right
    have h1 : (⌊t0 / dt⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  -- N_est (j + 1) is PosDef with (δ₃/2) • 1 ⪯ N_est (j + 1)
  have hNest_pd : ∀ j ∈ Set.Icc k (k + M),
      (N_est (j + 1)).PosDef ∧ LoewnerLE ((δ₃ / 2) • (1 : Matrix ι ι ℝ)) (N_est (j + 1)) := by
    intro j hj
    have h1 := loewnerLE_smul (c := (2 : ℝ)⁻¹) (by norm_num) (hDP.2.2.1 (j + 1) (by omega))
    rw [smul_smul, show (2 : ℝ)⁻¹ * δ₃ = δ₃ / 2 by ring] at h1
    have hle := loewnerLE_trans h1 (hN_comp j hj).1
    exact ⟨posDef_of_loewnerLE_smul_one (by positivity) hle, hle⟩
  -- Core single-step decrease with innovation quadratic term!
  have hstep_dec : ∀ j ∈ Set.Icc k (k + M), ∀ u : Fin d → ℝ,
      let xprior := Phi (max t0 ((j : ℝ) * dt)) (((j : ℝ) + 1) * dt) *ᵥ u
      let Ppr := Ps j (((j : ℝ) + 1) * dt)
      let S := H * Ppr * Hᵀ + N_est (j + 1)
      let u' := (1 - kalmanGain Ppr H (N_est (j + 1)) * H) *ᵥ xprior
      S.PosDef ∧
      u' ⬝ᵥ ((Ps (j + 1) (max t0 (((j + 1 : ℕ) : ℝ) * dt)))⁻¹ *ᵥ u') ≤
        u ⬝ᵥ ((Ps j (max t0 ((j : ℝ) * dt)))⁻¹ *ᵥ u) - (H *ᵥ xprior) ⬝ᵥ (S⁻¹ *ᵥ (H *ᵥ xprior)) := by
    intro j hj u xprior Ppr S u'
    have hj_ge : ⌊t0 / dt⌋₊ ≤ j := le_trans hk hj.1
    have hPpost_next : Ps (j + 1) (max t0 (((j + 1 : ℕ) : ℝ) * dt)) =
        (1 - kalmanGain Ppr H (N_est (j + 1)) * H) * Ppr := by
      rw [ha_eq (j + 1) (by omega)]
      simpa [Ppr, Nat.cast_add, Nat.cast_one] using (hRic j (ha_ge j hj_ge)).2.2
    have hprop := propagation_lyap_mono hPhi (ha_le_b j hj_ge) (hRic j (ha_ge j hj_ge)).2.1
      (fun t ht => (hQ_comp j hj t ht).1) (hPpost_b j ⟨hj.1, Nat.le_succ_of_le hj.2⟩).1 (hPprior_b j hj).1 u
    obtain ⟨hS_pd, hupd⟩ := kalman_update_lyap (hPprior_b j hj).1 H (hNest_pd j hj).1 xprior
    refine ⟨hS_pd, ?_⟩
    rw [hPpost_next, hupd]; linarith
  -- Part 1: Single-step monotonicity
  have hpart1 : ∀ j ∈ Set.Icc k (k + M), ∀ u : Fin d → ℝ,
      let u' := (1 - kalmanGain (Ps j (((j : ℝ) + 1) * dt)) H (N_est (j + 1)) * H) *ᵥ
        (Phi (max t0 ((j : ℝ) * dt)) (((j : ℝ) + 1) * dt) *ᵥ u)
      u' ⬝ᵥ ((Ps (j + 1) (max t0 (((j + 1 : ℕ) : ℝ) * dt)))⁻¹ *ᵥ u') ≤
        u ⬝ᵥ ((Ps j (max t0 ((j : ℝ) * dt)))⁻¹ *ᵥ u) := by
    intro j hj u
    obtain ⟨hS_pd, hdec⟩ := hstep_dec j hj u
    have hnn : 0 ≤ (H *ᵥ (Phi (max t0 ((j : ℝ) * dt)) (((j : ℝ) + 1) * dt) *ᵥ u)) ⬝ᵥ
        ((H * Ps j (((j : ℝ) + 1) * dt) * Hᵀ + N_est (j + 1))⁻¹ *ᵥ
          (H *ᵥ (Phi (max t0 ((j : ℝ) * dt)) (((j : ℝ) + 1) * dt) *ᵥ u))) :=
      (posSemidef_iff_real.mp (posDef_posSemidef (posDef_inv hS_pd))).2 _
    linarith
  refine ⟨hpart1, fun y hy => ?_⟩
  -- Part 2: (M + 1)-step block contraction!
  set k' := k + M + 1
  set V : ℕ → ℝ := fun r => y r ⬝ᵥ ((Ps r (max t0 ((r : ℝ) * dt)))⁻¹ *ᵥ y r)
  set xpr : ℕ → Fin d → ℝ := fun i =>
    Phi (max t0 (((i - 1 : ℕ) : ℝ) * dt)) ((i : ℝ) * dt) *ᵥ y (i - 1)
  set z : ℕ → ι → ℝ := fun i => H *ᵥ xpr i
  set Smat : ℕ → Matrix ι ι ℝ := fun i => H * Ps (i - 1) ((i : ℝ) * dt) * Hᵀ + N_est i
  set Lmat : ℕ → Matrix (Fin d) ι ℝ := fun i => kalmanGain (Ps (i - 1) ((i : ℝ) * dt)) H (N_est i)
  -- Telescoping Lyapunov decrease: ∑_{i=k+1}^{k'} z_iᵀ S_i⁻¹ z_i ≤ V k - V k'
  have htele : ∑ i ∈ Finset.Icc (k + 1) k', z i ⬝ᵥ ((Smat i)⁻¹ *ᵥ z i) ≤ V k - V k' := by
    have hind : ∀ s : ℕ, s ≤ M + 1 →
        ∑ i ∈ Finset.Icc (k + 1) (k + s), z i ⬝ᵥ ((Smat i)⁻¹ *ᵥ z i) ≤ V k - V (k + s) := by
      intro s hs
      induction s with
      | zero => simp
      | succ s ih =>
        have hIcc : Finset.Icc (k + 1) (k + (s + 1)) =
            insert (k + s + 1) (Finset.Icc (k + 1) (k + s)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hst := (hstep_dec (k + s) ⟨by omega, by omega⟩ (y (k + s))).2
        have hy_s := hy (k + s) ⟨by omega, by omega⟩
        have h1 : k + s + 1 - 1 = k + s := by omega
        have hcast : (((k + s : ℕ) : ℝ) + 1) * dt = ((k + s + 1 : ℕ) : ℝ) * dt := by push_cast; ring
        have hst' : V (k + s + 1) ≤ V (k + s) - z (k + s + 1) ⬝ᵥ ((Smat (k + s + 1))⁻¹ *ᵥ z (k + s + 1)) := by
          dsimp only [V, z, xpr, Smat]
          rw [h1, hy_s]
          simpa only [hcast] using hst
        have hih := ih (Nat.le_of_succ_le hs)
        have : k + (s + 1) = k + s + 1 := by omega
        rw [this]; linarith
    exact hind (M + 1) le_rfl
  -- Backward identity: for every i ∈ [k + 1, k'],
  -- Phi (k'*dt) (i*dt) *ᵥ y k' = xpr i - ∑ r ∈ Icc i k', Phi (r*dt) (i*dt) *ᵥ (Lmat r *ᵥ z r)
  have hback : ∀ i ∈ Finset.Icc (k + 1) k',
      Phi ((k' : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y k' =
        xpr i - ∑ r ∈ Finset.Icc i k', Phi ((r : ℝ) * dt) ((i : ℝ) * dt) *ᵥ (Lmat r *ᵥ z r) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    -- First show by induction on s that Phi ((i+s)*dt) (i*dt) *ᵥ y (i+s) = y i - ∑ r ∈ Icc (i+1) (i+s), ...
    have hind : ∀ s : ℕ, i + s ≤ k' →
        Phi (((i + s : ℕ) : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y (i + s) =
          y i - ∑ r ∈ Finset.Icc (i + 1) (i + s), Phi ((r : ℝ) * dt) ((i : ℝ) * dt) *ᵥ (Lmat r *ᵥ z r) := by
      intro s hs
      induction s with
      | zero =>
        simp [(hPhi _).1]
      | succ s ih =>
        have hIcc : Finset.Icc (i + 1) (i + (s + 1)) =
            insert (i + s + 1) (Finset.Icc (i + 1) (i + s)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hy_step := hy (i + s) ⟨by omega, by omega⟩
        have ha_is : max t0 (((i + s : ℕ) : ℝ) * dt) = ((i + s : ℕ) : ℝ) * dt := ha_eq (i + s) (by omega)
        have hcast : (((i + s : ℕ) : ℝ) + 1) * dt = ((i + s + 1 : ℕ) : ℝ) * dt := by push_cast; ring
        have h1 : i + s + 1 - 1 = i + s := by omega
        have hy_rewrite : y (i + s + 1) =
            Phi (((i + s : ℕ) : ℝ) * dt) (((i + s + 1 : ℕ) : ℝ) * dt) *ᵥ y (i + s) -
              Lmat (i + s + 1) *ᵥ z (i + s + 1) := by
          rw [hy_step, ha_is, hcast, sub_mulVec, one_mulVec, ← mulVec_mulVec]
          simp only [Lmat, z, xpr, h1, ha_is]
        have hcomp : Phi (((i + s + 1 : ℕ) : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y (i + s + 1) =
            Phi (((i + s : ℕ) : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y (i + s) -
              Phi (((i + s + 1 : ℕ) : ℝ) * dt) ((i : ℝ) * dt) *ᵥ (Lmat (i + s + 1) *ᵥ z (i + s + 1)) := by
          rw [hy_rewrite, mulVec_sub, mulVec_mulVec, hcocycle]
        have heq_add : i + (s + 1) = i + s + 1 := by omega
        rw [hIcc, Finset.sum_insert (by simp), heq_add, hcomp, ih (Nat.le_of_succ_le hs)]
        abel
    have hfull := hind (k' - i) (by omega)
    have hk'_eq : i + (k' - i) = k' := Nat.add_sub_cancel' hi.2
    rw [hk'_eq] at hfull
    -- Also y i = xpr i - Lmat i *ᵥ z i!
    have hyi : y i = xpr i - Lmat i *ᵥ z i := by
      have hy_prev := hy (i - 1) ⟨by omega, by omega⟩
      have hi1 : i - 1 + 1 = i := by omega
      have hcast : (((i - 1 : ℕ) : ℝ) + 1) * dt = (i : ℝ) * dt := by
        have h1 : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast hi1
        rw [h1]
      rw [hi1, hcast, sub_mulVec, one_mulVec, ← mulVec_mulVec] at hy_prev
      exact hy_prev
    have hIcc_i : Finset.Icc i k' = insert i (Finset.Icc (i + 1) k') := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_i, Finset.sum_insert (by simp), hfull, hyi, (hPhi _).1, one_mulVec]
    abel
  -- Bound each term (H *ᵥ Phi (k'*dt) (i*dt) *ᵥ y k')ᵀ (N_est i)⁻¹ (...) in terms of ∑ z_rᵀ S_r⁻¹ z_r!
  have hterm_bound : ∀ i ∈ Finset.Icc (k + 1) k',
      (H *ᵥ (Phi ((k' : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y k')) ⬝ᵥ
          ((N_est i)⁻¹ *ᵥ (H *ᵥ (Phi ((k' : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y k'))) ≤
        ((M + 2 : ℕ) : ℝ) * (CS * (z i ⬝ᵥ ((Smat i)⁻¹ *ᵥ z i)) +
          CL * ∑ r ∈ Finset.Icc (k + 1) k', z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r)) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hi1 : i - 1 + 1 = i := by omega
    have hi_mem : i - 1 ∈ Set.Icc k (k + M) := ⟨by omega, by omega⟩
    have hNi_pd : (N_est i).PosDef := by have := (hNest_pd (i - 1) hi_mem).1; rwa [hi1] at this
    have hNi_lo : LoewnerLE ((δ₃ / 2) • (1 : Matrix ι ι ℝ)) (N_est i) := by
      have := (hNest_pd (i - 1) hi_mem).2; rwa [hi1] at this
    have hNi_inv_pd : (N_est i)⁻¹.PosDef := posDef_inv hNi_pd
    have hNi_inv_hi : LoewnerLE (N_est i)⁻¹ ((2 / δ₃) • (1 : Matrix ι ι ℝ)) := by
      have h := loewnerLE_inv_smul_one (by positivity : (0 : ℝ) < δ₃ / 2) hNi_pd hNi_lo
      rwa [inv_div] at h
    -- Smat i ⪯ CS • N_est i ⇒ (N_est i)⁻¹ ⪯ CS • (Smat i)⁻¹
    have hSi_le : LoewnerLE (Smat i) (CS • N_est i) := by
      have hcast : (((i - 1 : ℕ) : ℝ) + 1) * dt = (i : ℝ) * dt := by
        have h1 : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast hi1
        rw [h1]
      have hPpr_hi : LoewnerLE (Ps (i - 1) ((i : ℝ) * dt)) (γmax • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        have := (hPprior_b (i - 1) hi_mem).2.2; rwa [hcast] at this
      have hHPH_hi : LoewnerLE (H * Ps (i - 1) ((i : ℝ) * dt) * Hᵀ) ((γmax * (frob H) ^ 2) • (1 : Matrix ι ι ℝ)) := by
        have h1 : LoewnerLE (H * Ps (i - 1) ((i : ℝ) * dt) * Hᵀ) (γmax • (H * Hᵀ)) := by
          simpa [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using loewnerLE_conj' hPpr_hi H
        have h2 : LoewnerLE (H * Hᵀ) ((frob H) ^ 2 • (1 : Matrix ι ι ℝ)) := by
          rw [loewnerLE_iff]
          refine ⟨by simp [transpose_sub, transpose_mul], fun v => ?_⟩
          have hl : v ⬝ᵥ ((H * Hᵀ) *ᵥ v) = (Hᵀ *ᵥ v) ⬝ᵥ (Hᵀ *ᵥ v) := by
            simpa [Matrix.mul_one, transpose_transpose] using quad_conj (1 : Matrix (Fin d) (Fin d) ℝ) Hᵀ v
          rw [hl, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
          have hfT : frob Hᵀ = frob H := by
            unfold frob; congr 1; rw [Finset.sum_comm]; rfl
          simpa [hfT] using mulVec_eucNormSq_le_frob_sq Hᵀ v
        have h3 := loewnerLE_smul (le_of_lt hγmax) h2
        rw [smul_smul] at h3
        exact loewnerLE_trans h1 h3
      have h1_le_N : LoewnerLE ((γmax * (frob H) ^ 2) • (1 : Matrix ι ι ℝ))
          ((2 * γmax * (frob H) ^ 2 / δ₃) • N_est i) := by
        have h := loewnerLE_smul (by positivity : (0 : ℝ) ≤ 2 * γmax * (frob H) ^ 2 / δ₃) hNi_lo
        rw [smul_smul, show (2 * γmax * (frob H) ^ 2 / δ₃) * (δ₃ / 2) = γmax * (frob H) ^ 2 by
          field_simp [ne_of_gt hδ₃]] at h
        exact h
      have hadd := loewnerLE_add (loewnerLE_trans hHPH_hi h1_le_N)
        (by rw [loewnerLE_iff]; exact ⟨by simp, fun _ => le_rfl⟩ : LoewnerLE (N_est i) (N_est i))
      have hCS_eq : (2 * γmax * (frob H) ^ 2 / δ₃) • N_est i + N_est i = CS • N_est i := by
        dsimp [CS]; rw [add_smul, one_smul, add_comm]
      rwa [hCS_eq] at hadd
    have hSi_pd : (Smat i).PosDef := by
      have hcast : (((i - 1 : ℕ) : ℝ) + 1) * dt = (i : ℝ) * dt := by
        have h1 : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast hi1
        rw [h1]
      have hPpr_pd : (Ps (i - 1) ((i : ℝ) * dt)).PosDef := by
        have := (hPprior_b (i - 1) hi_mem).1; rwa [hcast] at this
      have h := (kalman_update_lyap hPpr_pd H hNi_pd 0).1
      exact h
    have hNi_inv_le_Si : LoewnerLE (N_est i)⁻¹ (CS • (Smat i)⁻¹) := by
      have hCS_N : (CS • N_est i).PosDef := posDef_of_loewnerLE_smul_one (by positivity : 0 < CS * (δ₃ / 2))
        (by have h := loewnerLE_smul (le_of_lt hCS) hNi_lo; rwa [smul_smul] at h)
      have hinv := loewnerLE_inv_anti hSi_pd hCS_N hSi_le
      have hCS_inv : (CS • N_est i)⁻¹ = CS⁻¹ • (N_est i)⁻¹ := by
        apply Matrix.inv_eq_right_inv
        rw [smul_mul_smul_comm, mul_inv_cancel₀ (ne_of_gt hCS), one_smul,
          mul_nonsing_inv _ (posDef_isUnit_det hNi_pd)]
      rw [hCS_inv] at hinv
      have hmul := loewnerLE_smul (le_of_lt hCS) hinv
      rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt hCS), one_smul] at hmul
    -- Apply hback and quad_sum_le_card_mul_sum over Option ℕ (None ↦ z i, Some r ↦ -H Phi_r^i L_r z_r)!
    have hvec_eq : H *ᵥ (Phi ((k' : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y k') =
        z i + ∑ r ∈ Finset.Icc i k', -(H *ᵥ (Phi ((r : ℝ) * dt) ((i : ℝ) * dt) *ᵥ (Lmat r *ᵥ z r))) := by
      rw [hback i (Finset.mem_Icc.mpr hi), mulVec_sub, sub_eq_add_neg]
      congr 1
      have hmv_sum : ∀ (s : Finset ℕ) (f : ℕ → Fin d → ℝ), H *ᵥ (∑ r ∈ s, f r) = ∑ r ∈ s, H *ᵥ f r := by
        intro s f; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]
      rw [hmv_sum, ← Finset.sum_neg_distrib]
    set S_idx : Finset (Option ℕ) := insert none ((Finset.Icc i k').image some)
    set ufn : Option ℕ → ι → ℝ := fun o => match o with
      | none => z i
      | some r => -(H *ᵥ (Phi ((r : ℝ) * dt) ((i : ℝ) * dt) *ᵥ (Lmat r *ᵥ z r)))
    have hsum_opt : ∑ o ∈ S_idx, ufn o = H *ᵥ (Phi ((k' : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y k') := by
      rw [Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h), hvec_eq]
    have hcard_opt : (S_idx.card : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by
      have hc : S_idx.card ≤ M + 2 := by
        calc S_idx.card ≤ 1 + ((Finset.Icc i k').image some).card := by
              rw [Finset.card_insert_of_notMem (by simp)]; omega
          _ ≤ 1 + (Finset.Icc i k').card := Nat.add_le_add_left Finset.card_image_le 1
          _ ≤ M + 2 := by rw [Nat.card_Icc]; omega
      exact_mod_cast hc
    have hcs_opt := quad_sum_le_card_mul_sum (posDef_posSemidef hNi_inv_pd) S_idx ufn
    rw [hsum_opt, Finset.sum_insert (by simp),
      Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)] at hcs_opt
    -- Bound term 0 (none): z i ⬝ᵥ (N_est i)⁻¹ *ᵥ z i ≤ CS * (z i ⬝ᵥ (Smat i)⁻¹ *ᵥ z i)
    have ht0_le : z i ⬝ᵥ ((N_est i)⁻¹ *ᵥ z i) ≤ CS * (z i ⬝ᵥ ((Smat i)⁻¹ *ᵥ z i)) := by
      simpa [smul_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hNi_inv_le_Si).2 (z i)
    -- Bound each term r ∈ [i, k']: (ufn (some r))ᵀ (N_est i)⁻¹ (ufn (some r)) ≤ CL * (z r ⬝ᵥ S_r⁻¹ z r)
    have htr_le : ∀ r ∈ Finset.Icc i k',
        ufn (some r) ⬝ᵥ ((N_est i)⁻¹ *ᵥ ufn (some r)) ≤ CL * (z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r)) := by
      intro r hr
      simp only [Finset.mem_Icc] at hr
      have hr1 : r - 1 + 1 = r := by omega
      have hr_mem : r - 1 ∈ Set.Icc k (k + M) := ⟨by omega, by omega⟩
      have hcast_r : (((r - 1 : ℕ) : ℝ) + 1) * dt = (r : ℝ) * dt := by
        have h1 : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hr1
        rw [h1]
      have hPpr_r_pd : (Ps (r - 1) ((r : ℝ) * dt)).PosDef := by
        have := (hPprior_b (r - 1) hr_mem).1; rwa [hcast_r] at this
      have hPpr_r_hi : LoewnerLE (Ps (r - 1) ((r : ℝ) * dt)) (γmax • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        have := (hPprior_b (r - 1) hr_mem).2.2; rwa [hcast_r] at this
      have hNr_pd : (N_est r).PosDef := by have := (hNest_pd (r - 1) hr_mem).1; rwa [hr1] at this
      have hNr_lo : LoewnerLE ((δ₃ / 2) • (1 : Matrix ι ι ℝ)) (N_est r) := by
        have := (hNest_pd (r - 1) hr_mem).2; rwa [hr1] at this
      have hSr_pd : (Smat r).PosDef := (kalman_update_lyap hPpr_r_pd H hNr_pd 0).1
      have hSr_lo : LoewnerLE ((δ₃ / 2) • (1 : Matrix ι ι ℝ)) (Smat r) := by
        have h0 : LoewnerLE (0 : Matrix (Fin d) (Fin d) ℝ) (Ps (r - 1) ((r : ℝ) * dt)) := by
          simpa [LoewnerLE] using posDef_posSemidef hPpr_r_pd
        have hHPH : (H * Ps (r - 1) ((r : ℝ) * dt) * Hᵀ).PosSemidef := by
          simpa [LoewnerLE] using loewnerLE_conj' h0 H
        have hN_le_S : LoewnerLE (N_est r) (Smat r) := by
          rw [LoewnerLE]; dsimp [Smat]; rw [add_sub_cancel_right]; exact hHPH
        exact loewnerLE_trans hNr_lo hN_le_S
      have hSr_inv_hi : LoewnerLE (Smat r)⁻¹ ((2 / δ₃) • (1 : Matrix ι ι ℝ)) := by
        have h := loewnerLE_inv_smul_one (by positivity : (0 : ℝ) < δ₃ / 2) hSr_pd hSr_lo
        rwa [inv_div] at h
      have hSinv_z : ((Smat r)⁻¹ *ᵥ z r) ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r) ≤
          (2 / δ₃) * (z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r)) :=
        (posSemidef_mulVec_sq_le (posDef_posSemidef (posDef_inv hSr_pd)) (by positivity) hSr_inv_hi (z r)).1
      have hHT_z : (Hᵀ *ᵥ ((Smat r)⁻¹ *ᵥ z r)) ⬝ᵥ (Hᵀ *ᵥ ((Smat r)⁻¹ *ᵥ z r)) ≤
          (frob H) ^ 2 * (((Smat r)⁻¹ *ᵥ z r) ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r)) := by
        have hfT : frob Hᵀ = frob H := by unfold frob; congr 1; rw [Finset.sum_comm]; rfl
        simpa [hfT] using mulVec_eucNormSq_le_frob_sq Hᵀ ((Smat r)⁻¹ *ᵥ z r)
      have hL_z : eucNormSq (Lmat r *ᵥ z r) ≤
          γmax ^ 2 * (frob H) ^ 2 * (2 / δ₃) * (z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r)) := by
        have hLeq : Lmat r *ᵥ z r = Ps (r - 1) ((r : ℝ) * dt) *ᵥ (Hᵀ *ᵥ ((Smat r)⁻¹ *ᵥ z r)) := by
          simp only [Lmat, kalmanGain, Smat, Matrix.mul_assoc, mulVec_mulVec]
        rw [hLeq]
        have hPsq := (posSemidef_mulVec_sq_le (posDef_posSemidef hPpr_r_pd) (le_of_lt hγmax)
          hPpr_r_hi (Hᵀ *ᵥ ((Smat r)⁻¹ *ᵥ z r))).2
        unfold eucNormSq
        calc _ ≤ γmax ^ 2 * ((Hᵀ *ᵥ ((Smat r)⁻¹ *ᵥ z r)) ⬝ᵥ (Hᵀ *ᵥ ((Smat r)⁻¹ *ᵥ z r))) := hPsq
          _ ≤ γmax ^ 2 * ((frob H) ^ 2 * (((Smat r)⁻¹ *ᵥ z r) ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r))) :=
              mul_le_mul_of_nonneg_left hHT_z (sq_nonneg _)
          _ ≤ γmax ^ 2 * ((frob H) ^ 2 * ((2 / δ₃) * (z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSinv_z (sq_nonneg _)) (sq_nonneg _)
          _ = _ := by ring
      have hPhi_z : eucNormSq (Phi ((r : ℝ) * dt) ((i : ℝ) * dt) *ᵥ (Lmat r *ᵥ z r)) ≤
          c ^ M * eucNormSq (Lmat r *ᵥ z r) := by
        have h1 := boundedTransition_grid_mulVec hdt (le_of_lt hc0) hPhi hbdd hr.1 (Lmat r *ᵥ z r)
        have hpow : c ^ (r - i) ≤ c ^ M := pow_le_pow_right₀ hc1 (by omega)
        exact le_trans h1 (mul_le_mul_of_nonneg_right hpow (eucNormSq_nonneg _))
      have hH_z : (H *ᵥ (Phi ((r : ℝ) * dt) ((i : ℝ) * dt) *ᵥ (Lmat r *ᵥ z r))) ⬝ᵥ
            (H *ᵥ (Phi ((r : ℝ) * dt) ((i : ℝ) * dt) *ᵥ (Lmat r *ᵥ z r))) ≤
          (frob H) ^ 2 * eucNormSq (Phi ((r : ℝ) * dt) ((i : ℝ) * dt) *ᵥ (Lmat r *ᵥ z r)) :=
        mulVec_eucNormSq_le_frob_sq H _
      have hN_q : ufn (some r) ⬝ᵥ ((N_est i)⁻¹ *ᵥ ufn (some r)) ≤
          (2 / δ₃) * (ufn (some r) ⬝ᵥ ufn (some r)) := by
        simpa [smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hNi_inv_hi).2 (ufn (some r))
      have hneg_dot : ufn (some r) ⬝ᵥ ufn (some r) =
          (H *ᵥ (Phi ((r : ℝ) * dt) ((i : ℝ) * dt) *ᵥ (Lmat r *ᵥ z r))) ⬝ᵥ
            (H *ᵥ (Phi ((r : ℝ) * dt) ((i : ℝ) * dt) *ᵥ (Lmat r *ᵥ z r))) := by
        simp [ufn]
      rw [hneg_dot] at hN_q
      calc ufn (some r) ⬝ᵥ ((N_est i)⁻¹ *ᵥ ufn (some r))
          ≤ (2 / δ₃) * ((frob H) ^ 2 * (c ^ M *
              (γmax ^ 2 * (frob H) ^ 2 * (2 / δ₃) * (z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r))))) := by
            refine le_trans hN_q (mul_le_mul_of_nonneg_left ?_ (by positivity))
            refine le_trans hH_z (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
            exact le_trans hPhi_z (mul_le_mul_of_nonneg_left hL_z (pow_nonneg (le_of_lt hc0) M))
        _ = CL * (z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r)) := by dsimp [CL]; ring
    have hsum_r : ∑ r ∈ Finset.Icc i k', ufn (some r) ⬝ᵥ ((N_est i)⁻¹ *ᵥ ufn (some r)) ≤
        CL * ∑ r ∈ Finset.Icc (k + 1) k', z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r) := by
      calc ∑ r ∈ Finset.Icc i k', ufn (some r) ⬝ᵥ ((N_est i)⁻¹ *ᵥ ufn (some r))
          ≤ ∑ r ∈ Finset.Icc i k', CL * (z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r)) := Finset.sum_le_sum htr_le
        _ = CL * ∑ r ∈ Finset.Icc i k', z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r) := by rw [← Finset.mul_sum]
        _ ≤ CL * ∑ r ∈ Finset.Icc (k + 1) k', z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r) := by
            refine mul_le_mul_of_nonneg_left ?_ hCL
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hi.1 le_rfl) fun r hr _ => ?_
            simp only [Finset.mem_Icc] at hr
            have hr1 : r - 1 + 1 = r := by omega
            have hr_mem : r - 1 ∈ Set.Icc k (k + M) := ⟨by omega, by omega⟩
            have hcast_r : (((r - 1 : ℕ) : ℝ) + 1) * dt = (r : ℝ) * dt := by
              have h1 : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hr1
              rw [h1]
            have hPpr_r_pd : (Ps (r - 1) ((r : ℝ) * dt)).PosDef := by
              have := (hPprior_b (r - 1) hr_mem).1; rwa [hcast_r] at this
            have hNr_pd : (N_est r).PosDef := by have := (hNest_pd (r - 1) hr_mem).1; rwa [hr1] at this
            have hSr_pd : (Smat r).PosDef := (kalman_update_lyap hPpr_r_pd H hNr_pd 0).1
            exact (posSemidef_iff_real.mp (posDef_posSemidef (posDef_inv hSr_pd))).2 _
    have hsum_nn : 0 ≤ ufn none ⬝ᵥ ((N_est i)⁻¹ *ᵥ ufn none) +
        ∑ r ∈ Finset.Icc i k', ufn (some r) ⬝ᵥ ((N_est i)⁻¹ *ᵥ ufn (some r)) :=
      add_nonneg ((posSemidef_iff_real.mp (posDef_posSemidef hNi_inv_pd)).2 _)
        (Finset.sum_nonneg fun r _ => (posSemidef_iff_real.mp (posDef_posSemidef hNi_inv_pd)).2 _)
    calc _ ≤ (S_idx.card : ℝ) * (ufn none ⬝ᵥ ((N_est i)⁻¹ *ᵥ ufn none) +
              ∑ r ∈ Finset.Icc i k', ufn (some r) ⬝ᵥ ((N_est i)⁻¹ *ᵥ ufn (some r))) := hcs_opt
      _ ≤ ((M + 2 : ℕ) : ℝ) * (CS * (z i ⬝ᵥ ((Smat i)⁻¹ *ᵥ z i)) +
            CL * ∑ r ∈ Finset.Icc (k + 1) k', z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r)) :=
          mul_le_mul hcard_opt (add_le_add ht0_le hsum_r) hsum_nn (by positivity)
  -- Sum over i ∈ [k + 1, k'] and compare with obsGramian!
  have hLHS_ge : (β₁ / 2) * eucNormSq (y k') ≤
      ∑ i ∈ Finset.Icc (k + 1) k',
        (H *ᵥ (Phi ((k' : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y k')) ⬝ᵥ
          ((N_est i)⁻¹ *ᵥ (H *ᵥ (Phi ((k' : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y k'))) := by
    have hk'_sub : k' - M = k + 1 := by omega
    have hDP_obs := (hDP.2.2.2.2 k' (by omega)).1
    have hobs_q : β₁ * eucNormSq (y k') ≤ y k' ⬝ᵥ (obsGramian dt Phi H N_true M k' *ᵥ y k') := by
      simpa [eucNormSq, smul_mulVec, one_mulVec, dotProduct_smul] using (loewnerLE_iff.mp hDP_obs).2 (y k')
    have hquad_sum : ∀ (s : Finset ℕ) (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ),
        u ⬝ᵥ ((∑ i ∈ s, F i) *ᵥ u) = ∑ i ∈ s, u ⬝ᵥ (F i *ᵥ u) := by
      intro s F u; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, dotProduct_add, ih]
    rw [obsGramian, hk'_sub, hquad_sum] at hobs_q
    have hhalf : (β₁ / 2) * eucNormSq (y k') ≤
        ∑ i ∈ Finset.Icc (k + 1) k', (2 : ℝ)⁻¹ *
          (y k' ⬝ᵥ (((Phi ((k' : ℝ) * dt) ((i : ℝ) * dt))ᵀ * Hᵀ * (N_true i)⁻¹ * H *
            Phi ((k' : ℝ) * dt) ((i : ℝ) * dt)) *ᵥ y k')) := by
      rw [← Finset.mul_sum]; linarith
    refine le_trans hhalf (Finset.sum_le_sum fun i hi => ?_)
    simp only [Finset.mem_Icc] at hi
    have hi1 : i - 1 + 1 = i := by omega
    have hi_mem : i - 1 ∈ Set.Icc k (k + M) := ⟨by omega, by omega⟩
    have hNtrue_pd : (N_true i).PosDef := posDef_of_loewnerLE_smul_one hδ₃ (hDP.2.2.1 i (by omega))
    have hNest_pd_i : (N_est i).PosDef := by have := (hNest_pd (i - 1) hi_mem).1; rwa [hi1] at this
    have hcomp_i := (hN_comp (i - 1) hi_mem).2; rw [hi1] at hcomp_i
    have h2N_pd : ((2 : ℝ) • N_true i).PosDef :=
      posDef_of_loewnerLE_smul_one (by positivity : (0 : ℝ) < 2 * δ₃)
        (by have h := loewnerLE_smul (c := (2 : ℝ)) (by norm_num) (hDP.2.2.1 i (by omega)); rwa [smul_smul] at h)
    have hinv_lo : LoewnerLE ((2 : ℝ)⁻¹ • (N_true i)⁻¹) (N_est i)⁻¹ := by
      have h := loewnerLE_inv_anti hNest_pd_i h2N_pd hcomp_i
      have h2inv : ((2 : ℝ) • N_true i)⁻¹ = (2 : ℝ)⁻¹ • (N_true i)⁻¹ := by
        apply Matrix.inv_eq_right_inv
        rw [smul_mul_smul_comm, mul_inv_cancel₀ (by norm_num), one_smul,
          mul_nonsing_inv _ (posDef_isUnit_det hNtrue_pd)]
      rwa [h2inv] at h
    have hq_i := (loewnerLE_iff.mp hinv_lo).2 (H *ᵥ (Phi ((k' : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y k'))
    have hB := transpose_mul H (Phi ((k' : ℝ) * dt) ((i : ℝ) * dt))
    have hconj_eq := quad_conj (N_true i)⁻¹ (H * Phi ((k' : ℝ) * dt) ((i : ℝ) * dt)) (y k')
    rw [hB] at hconj_eq
    have heq : y k' ⬝ᵥ (((Phi ((k' : ℝ) * dt) ((i : ℝ) * dt))ᵀ * Hᵀ * (N_true i)⁻¹ * H *
          Phi ((k' : ℝ) * dt) ((i : ℝ) * dt)) *ᵥ y k') =
        (H *ᵥ (Phi ((k' : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y k')) ⬝ᵥ
          ((N_true i)⁻¹ *ᵥ (H *ᵥ (Phi ((k' : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y k'))) := by
      simpa [Matrix.mul_assoc, mulVec_mulVec] using hconj_eq
    rw [heq]; simpa [smul_mulVec, dotProduct_smul] using hq_i
  have hRHS_le : ∑ i ∈ Finset.Icc (k + 1) k',
        (H *ᵥ (Phi ((k' : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y k')) ⬝ᵥ
          ((N_est i)⁻¹ *ᵥ (H *ᵥ (Phi ((k' : ℝ) * dt) ((i : ℝ) * dt) *ᵥ y k'))) ≤
      Ctot * (V k - V k') := by
    have hcard : (Finset.Icc (k + 1) k').card = M + 1 := by rw [Nat.card_Icc]; omega
    calc _ ≤ ∑ i ∈ Finset.Icc (k + 1) k', ((M + 2 : ℕ) : ℝ) *
            (CS * (z i ⬝ᵥ ((Smat i)⁻¹ *ᵥ z i)) +
              CL * ∑ r ∈ Finset.Icc (k + 1) k', z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r)) :=
          Finset.sum_le_sum hterm_bound
      _ = ((M + 2 : ℕ) : ℝ) * (CS * (∑ i ∈ Finset.Icc (k + 1) k', z i ⬝ᵥ ((Smat i)⁻¹ *ᵥ z i)) +
            ((M + 1 : ℕ) : ℝ) * (CL * ∑ r ∈ Finset.Icc (k + 1) k', z r ⬝ᵥ ((Smat r)⁻¹ *ᵥ z r))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul]
      _ = Ctot * ∑ i ∈ Finset.Icc (k + 1) k', z i ⬝ᵥ ((Smat i)⁻¹ *ᵥ z i) := by dsimp [Ctot]; ring
      _ ≤ Ctot * (V k - V k') := mul_le_mul_of_nonneg_left htele (le_of_lt hCtot)
  -- Finally, V k' ≤ γmin⁻¹ * eucNormSq (y k'), so α_lyap * V k' ≤ V k - V k' ⇒ V k' ≤ ρ * V k!
  have hVk'_le : γmin * V k' ≤ eucNormSq (y k') := by
    have hP_lo := (hPpost_b k' ⟨by omega, le_rfl⟩).2.1
    have hP_pd := (hPpost_b k' ⟨by omega, le_rfl⟩).1
    have hinv_hi := loewnerLE_inv_smul_one hγmin hP_pd hP_lo
    have hq := (loewnerLE_iff.mp hinv_hi).2 (y k')
    have hq' : V k' ≤ γmin⁻¹ * eucNormSq (y k') := by
      simpa [V, eucNormSq, smul_mulVec, one_mulVec, dotProduct_smul] using hq
    have hmul := mul_le_mul_of_nonneg_left hq' (le_of_lt hγmin)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hγmin), one_mul] at hmul
  have hmain : α_lyap * V k' ≤ V k - V k' := by
    have h1 : (β₁ / 2) * (γmin * V k') ≤ Ctot * (V k - V k') := by
      have := mul_le_mul_of_nonneg_left hVk'_le (by positivity : (0 : ℝ) ≤ β₁ / 2)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hCtot))
    have hl : Ctot⁻¹ * (β₁ / 2 * (γmin * V k')) = α_lyap * V k' := by
      dsimp [α_lyap]; field_simp [ne_of_gt hCtot]
    have hr : Ctot⁻¹ * (Ctot * (V k - V k')) = V k - V k' := by
      field_simp [ne_of_gt hCtot]
    linarith
  have hfin : (1 + α_lyap) * V k' ≤ V k := by linarith
  have hmul := mul_le_mul_of_nonneg_left hfin (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 1 + α_lyap))
  rw [← mul_assoc, inv_mul_cancel₀ (by linarith : (1 + α_lyap) ≠ 0), one_mul] at hmul
  exact hmul
