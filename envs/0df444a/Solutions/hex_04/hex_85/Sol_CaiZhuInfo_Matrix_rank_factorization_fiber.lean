-- Prove2me | solution 1 for CaiZhuInfo.Matrix.rank_factorization_fiber
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:00:50.200175+00:00
-- url     : https://prove2.me/submissions/707c6d76-6abb-4679-b2fa-55eabaf24be3

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct

open scoped Classical

namespace CZ_RANK
open CaiZhuInfo.Matrix

variable {F : Type} [Field F] [Fintype F]

theorem card_mat (t s : ℕ) :
    Fintype.card (Matrix (Fin t) (Fin s) F) = Fintype.card F ^ (t * s) := by
  rw [show Fintype.card (Matrix (Fin t) (Fin s) F) = Fintype.card (Fin t → Fin s → F) from rfl]
  simp [← pow_mul, mul_comm]

theorem ker_card {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [Fintype V] [Fintype W] (f : V →ₗ[F] W) (hf : Function.Surjective f) :
    (Finset.univ.filter fun v => f v = 0).card * Fintype.card W = Fintype.card V := by
  have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  have h2 : Nat.card (V ⧸ LinearMap.ker f) = Nat.card W :=
    Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv
  have h3 : Nat.card (LinearMap.ker f) = (Finset.univ.filter fun v => f v = 0).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => LinearMap.mem_ker)
  rw [← h3, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← h2, ← h1]

def phi {t s : ℕ} (E : Mat F t s) : Mat F t s →ₗ[F] F where
  toFun Λ := CaiZhuInfo.Matrix.frobenius Λ E
  map_add' A B := by
    simp [CaiZhuInfo.Matrix.frobenius, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp [CaiZhuInfo.Matrix.frobenius, Finset.mul_sum, mul_assoc]

theorem frob_count {t s : ℕ} (E : Mat F t s) (hE : E ≠ 0) :
    ((Finset.univ.filter fun Λ : Mat F t s => Λ ≠ 0 ∧ CaiZhuInfo.Matrix.frobenius Λ E ≠ 0).card : ℝ) =
      ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (t * s - 1) := by
  obtain ⟨i0, j0, hij⟩ : ∃ i j, E i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hE (Matrix.ext fun i j => h i j)
  have hsurj : Function.Surjective (phi E) := by
    intro c
    refine ⟨Matrix.of fun i j => if i = i0 ∧ j = j0 then c / E i0 j0 else 0, ?_⟩
    simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, CaiZhuInfo.Matrix.frobenius, Matrix.of_apply]
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single j0]
      · simp [div_mul_cancel₀ _ hij]
      · intro j _ hj; simp [hj]
      · simp
    · intro i _ hi; simp [hi]
    · simp
  have hk := ker_card (phi E) hsurj
  rw [card_mat] at hk
  have hfilter : (Finset.univ.filter fun Λ : Mat F t s => Λ ≠ 0 ∧ CaiZhuInfo.Matrix.frobenius Λ E ≠ 0) =
      Finset.univ.filter fun Λ : Mat F t s => ¬ (phi E Λ = 0) := by
    apply Finset.filter_congr
    intro Λ _
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      rintro rfl
      exact h (map_zero (phi E))
  rw [hfilter]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Mat F t s))) (fun Λ => phi E Λ = 0)
  rw [Finset.card_univ, card_mat] at hsplit
  have hts : 1 ≤ t * s := by
    have : 0 < t := Fin.pos i0
    have : 0 < s := Fin.pos j0
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hpow : (Fintype.card F : ℝ) ^ (t * s) = Fintype.card F * (Fintype.card F : ℝ) ^ (t * s - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hk' : ((Finset.univ.filter fun v : Mat F t s => phi E v = 0).card : ℝ) * Fintype.card F =
      (Fintype.card F : ℝ) ^ (t * s) := by exact_mod_cast hk
  have hs' : ((Finset.univ.filter fun v : Mat F t s => phi E v = 0).card : ℝ) +
      ((Finset.univ.filter fun v : Mat F t s => ¬ phi E v = 0).card : ℝ) =
      (Fintype.card F : ℝ) ^ (t * s) := by exact_mod_cast hsplit
  rw [hpow] at hk' hs'
  have hK : ((Finset.univ.filter fun v : Mat F t s => phi E v = 0).card : ℝ) =
      (Fintype.card F : ℝ) ^ (t * s - 1) := by
    have := hk'
    rw [mul_comm] at this
    exact mul_left_cancel₀ hq.ne' this
  linarith [hK, hs']

theorem right_inv {d s : ℕ} (R : Matrix (Fin d) (Fin s) F) (hR : R.rank = d) :
    ∃ P : Matrix (Fin s) (Fin d) F, R * P = 1 := by
  have hrange : LinearMap.range R.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]; exact hR
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective R.mulVecLin hrange
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one, Matrix.toLin'_apply']
  exact hg

theorem left_inv {d t : ℕ} (A : Matrix (Fin t) (Fin d) F) (hA : A.rank = d) :
    ∃ B : Matrix (Fin d) (Fin t) F, B * A = 1 := by
  obtain ⟨P, hP⟩ := right_inv A.transpose (by rw [Matrix.rank_transpose]; exact hA)
  refine ⟨P.transpose, ?_⟩
  rw [← Matrix.transpose_transpose A, ← Matrix.transpose_mul, hP, Matrix.transpose_one]

theorem rank_prod {d t s : ℕ} (L : Matrix (Fin d) (Fin t) F) (R : Matrix (Fin d) (Fin s) F)
    (hL : L.rank = d) (hR : R.rank = d) : (L.transpose * R).rank = d := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_right _ _).trans hR.le
  · obtain ⟨P, hP⟩ := right_inv R hR
    have h1 := Matrix.rank_mul_le_left (L.transpose * R) P
    rw [Matrix.mul_assoc, hP, Matrix.mul_one, Matrix.rank_transpose, hL] at h1
    exact h1

theorem exists_fact {d t s : ℕ} (Λ : Matrix (Fin t) (Fin s) F) (hΛ : Λ.rank = d) :
    ∃ (A : Matrix (Fin t) (Fin d) F) (B : Matrix (Fin d) (Fin s) F), A * B = Λ := by
  set f := Λ.mulVecLin
  set W := LinearMap.range f
  have hW : Module.finrank F W = Module.finrank F (Fin d → F) := by
    rw [Module.finrank_fin_fun]; exact hΛ
  let e : W ≃ₗ[F] (Fin d → F) := LinearEquiv.ofFinrankEq W (Fin d → F) hW
  refine ⟨LinearMap.toMatrix' (W.subtype ∘ₗ e.symm.toLinearMap),
    LinearMap.toMatrix' (e.toLinearMap ∘ₗ f.rangeRestrict), ?_⟩
  rw [← LinearMap.toMatrix'_comp]
  have : (W.subtype ∘ₗ e.symm.toLinearMap) ∘ₗ (e.toLinearMap ∘ₗ f.rangeRestrict) = Matrix.toLin' Λ := by
    ext v
    simp [f, W, Matrix.toLin'_apply']
  rw [this, LinearMap.toMatrix'_toLin']

theorem fiber_card {d t s : ℕ} (Λ : Matrix (Fin t) (Fin s) F) (hΛ : Λ.rank = d) :
    ((fullRowRankMatrices F d t ×ˢ fullRowRankMatrices F d s).filter
        fun LR => LR.1.transpose * LR.2 = Λ).card =
      (Finset.univ.filter fun A : Matrix (Fin d) (Fin d) F => IsUnit A.det).card := by
  obtain ⟨A0, B0, hAB⟩ := exists_fact (d := d) Λ hΛ
  have hA0 : A0.rank = d := by
    apply le_antisymm (Matrix.rank_le_width A0)
    have := Matrix.rank_mul_le_left A0 B0; rw [hAB, hΛ] at this; exact this
  have hB0 : B0.rank = d := by
    apply le_antisymm (Matrix.rank_le_height B0)
    have := Matrix.rank_mul_le_right A0 B0; rw [hAB, hΛ] at this; exact this
  set L0 := A0.transpose with hL0def
  have hL0 : L0.rank = d := by rw [hL0def, Matrix.rank_transpose]; exact hA0
  obtain ⟨M, hM⟩ := right_inv L0 hL0
  symm
  apply Finset.card_bij (fun A _ => (A * L0, (A⁻¹).transpose * B0))
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    simp only [Finset.mem_filter, Finset.mem_product, fullRowRankMatrices, Finset.mem_univ,
      true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply le_antisymm ((Matrix.rank_mul_le_right _ _).trans hL0.le)
      have h1 := Matrix.rank_mul_le_right A⁻¹ (A * L0)
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul, hL0] at h1
      exact h1
    · apply le_antisymm ((Matrix.rank_mul_le_right _ _).trans hB0.le)
      have h1 := Matrix.rank_mul_le_right A.transpose ((A⁻¹).transpose * B0)
      rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hA,
        Matrix.transpose_one, Matrix.one_mul, hB0] at h1
      exact h1
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose,
        ← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hA, Matrix.transpose_one,
        Matrix.one_mul, hL0def, Matrix.transpose_transpose, hAB]
  · intro A hA A' hA' h
    have h1 : A * L0 = A' * L0 := congrArg Prod.fst h
    calc A = A * L0 * M := by rw [Matrix.mul_assoc, hM, Matrix.mul_one]
      _ = A' * L0 * M := by rw [h1]
      _ = A' := by rw [Matrix.mul_assoc, hM, Matrix.mul_one]
  · rintro ⟨L, R⟩ hLR
    simp only [Finset.mem_filter, Finset.mem_product, fullRowRankMatrices, Finset.mem_univ,
      true_and] at hLR
    obtain ⟨⟨hL, hR⟩, hLRΛ⟩ := hLR
    obtain ⟨P, hP⟩ := right_inv R hR
    obtain ⟨Lr, hLr⟩ := right_inv L hL
    set A := (B0 * P).transpose with hAdef
    have hLA : L = A * L0 := by
      have : L.transpose = L0.transpose * (B0 * P) := by
        calc L.transpose = L.transpose * R * P := by rw [Matrix.mul_assoc, hP, Matrix.mul_one]
          _ = L0.transpose * (B0 * P) := by
            rw [hLRΛ, hL0def, Matrix.transpose_transpose, ← Matrix.mul_assoc, hAB]
      rw [← Matrix.transpose_transpose L, this, Matrix.transpose_mul, hAdef,
        Matrix.transpose_transpose]
    have hAu : IsUnit A.det := by
      apply Matrix.isUnit_det_of_right_inverse (B := L0 * Lr)
      rw [← Matrix.mul_assoc, ← hLA, hLr]
    have hRA : B0 = A.transpose * R := by
      have h2 : L0.transpose * B0 = L0.transpose * (A.transpose * R) := by
        rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, ← hLA, hLRΛ, hL0def,
          Matrix.transpose_transpose, hAB]
      have h3 : M.transpose * L0.transpose = 1 := by
        rw [← Matrix.transpose_mul, hM, Matrix.transpose_one]
      calc B0 = M.transpose * L0.transpose * B0 := by rw [h3, Matrix.one_mul]
        _ = M.transpose * L0.transpose * (A.transpose * R) := by rw [Matrix.mul_assoc, h2,
          ← Matrix.mul_assoc]
        _ = A.transpose * R := by rw [h3, Matrix.one_mul]
    refine ⟨A, by simpa using hAu, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨hLA.symm, ?_⟩
    rw [hRA, ← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv A hAu,
      Matrix.transpose_one, Matrix.one_mul]

theorem fiber_main (d t s : ℕ) :
    (∀ L ∈ fullRowRankMatrices F d t, ∀ R ∈ fullRowRankMatrices F d s,
      (L.transpose * R).rank = d) ∧
    ∃ N : ℕ, 0 < N ∧ ∀ Λ : Mat F t s, Λ.rank = d →
      ((fullRowRankMatrices F d t ×ˢ fullRowRankMatrices F d s).filter
        fun LR => LR.1.transpose * LR.2 = Λ).card = N := by
  refine ⟨fun L hL R hR => ?_, ?_⟩
  · simp only [fullRowRankMatrices, Finset.mem_filter, Finset.mem_univ, true_and] at hL hR
    exact rank_prod L R hL hR
  · refine ⟨(Finset.univ.filter fun A : Matrix (Fin d) (Fin d) F => IsUnit A.det).card, ?_,
      fun Λ hΛ => fiber_card Λ hΛ⟩
    apply Finset.card_pos.mpr
    exact ⟨1, by simp⟩

end CZ_RANK

open CaiZhuInfo.Matrix in
theorem solution {F : Type} [Field F] [Fintype F]
    (d t s : ℕ) (hd : 0 < d) (hdt : d ≤ t) (hds : d ≤ s) :
    (∀ L ∈ fullRowRankMatrices F d t, ∀ R ∈ fullRowRankMatrices F d s,
      (L.transpose * R).rank = d) ∧
    ∃ N : ℕ, 0 < N ∧ ∀ Λ : Mat F t s, Λ.rank = d →
      ((fullRowRankMatrices F d t ×ˢ fullRowRankMatrices F d s).filter
        fun LR => LR.1.transpose * LR.2 = Λ).card = N :=
  CZ_RANK.fiber_main d t s
