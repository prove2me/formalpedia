-- Prove2me | solution 1 for CatalyticMatching.General.skew_rank_principal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:01:07.242166+00:00
-- url     : https://prove2.me/submissions/c5c26c45-b12e-4082-a185-8ef750aef788

import Definitions.hex_ff.hex_b9.Def_CatalyticMatching_General_Tutte

namespace SkewRankPrincipalAux
open Matrix Module

variable {n : ℕ}

def Skew (A : Matrix (Fin n) (Fin n) ℚ) : Prop := ∀ i j, A j i = -A i j

theorem exists_nonsing_principal {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) :
    ∃ X : Finset (Fin n), X.card = A.rank ∧
      (A.submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k)).det ≠ 0 := by
  classical
  obtain ⟨b, -, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := ℚ)
    (v := fun j : Fin n => Aᵀ j) (s := ∅) (t := Set.univ) (linearIndepOn_empty _ _)
    (Set.empty_subset _)
  set X : Finset (Fin n) := b.toFinset with hX
  set e := X.orderEmbOfFin rfl with he
  set u : Fin X.card → (Fin n → ℚ) := fun k => Aᵀ (e k) with hu
  have hmemX : ∀ k, e k ∈ b := by
    intro k; exact Set.mem_toFinset.1 (Finset.orderEmbOfFin_mem X rfl k)
  have hliu : LinearIndependent ℚ u := by
    have := LinearIndependent.comp hli (fun k => (⟨e k, hmemX k⟩ : b)) (by
      intro k l hkl; simpa using congrArg Subtype.val hkl)
    exact this
  have hrange : Set.range u = (fun j : Fin n => Aᵀ j) '' b := by
    have h1 : Set.range e = (X : Set (Fin n)) := Finset.range_orderEmbOfFin X rfl
    have h2 : (X : Set (Fin n)) = b := by simp [hX]
    ext z; constructor
    · rintro ⟨k, rfl⟩; exact ⟨e k, hmemX k, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have : t ∈ Set.range e := by rw [h1, h2]; exact ht
      obtain ⟨k, rfl⟩ := this
      exact ⟨k, rfl⟩
  have hspan' : ∀ t, Aᵀ t ∈ Submodule.span ℚ (Set.range u) := by
    intro t; rw [hrange]; exact hspan ⟨t, Set.mem_univ _, rfl⟩
  refine ⟨X, ?_, ?_⟩
  · have hsp : Submodule.span ℚ (Set.range u) = Submodule.span ℚ (Set.range (fun j => Aᵀ j)) := by
      apply le_antisymm
      · apply Submodule.span_mono; rintro _ ⟨k, rfl⟩; exact ⟨e k, rfl⟩
      · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; exact hspan' t
    have := finrank_span_eq_card hliu
    rw [hsp, Fintype.card_fin] at this
    rw [Matrix.rank, Matrix.range_mulVecLin]
    exact this.symm
  · intro hdet
    obtain ⟨w, hw0, hw⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
    apply hw0
    have hSw : ∀ m, ∑ k, A (e m) (e k) * w k = 0 := by
      intro m; have := congrFun hw m; simpa [mulVec, dotProduct] using this
    have hz : ∑ k, w k • u k = 0 := by
      ext t
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hspan' t)
      have hrow : ∀ k, A t (e k) = -∑ m, c m * A (e k) (e m) := by
        intro k
        have := congrFun hc (e k)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu, transpose_apply] at this
        rw [this, hA t (e k)]; ring
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu, transpose_apply, Pi.zero_apply]
      calc ∑ k, w k * A t (e k) = -∑ m, c m * ∑ k, w k * A (e k) (e m) := by
            simp only [hrow, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1; apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl
            intro k _; ring
        _ = 0 := by
            have : ∀ m, ∑ k, w k * A (e k) (e m) = 0 := by
              intro m
              have h := hSw m
              have : ∑ k, w k * A (e k) (e m) = -∑ k, A (e m) (e k) * w k := by
                rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _
                rw [hA (e m) (e k)]; ring
              rw [this, h, neg_zero]
            simp [this]
    exact funext (Fintype.linearIndependent_iff.1 hliu w hz)

theorem rank_even {A : Matrix (Fin n) (Fin n) ℚ} (hA : Skew A) : Even A.rank := by
  obtain ⟨X, hX, hdet⟩ := exists_nonsing_principal hA
  set S := A.submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k) with hSdef
  have hS : Sᵀ = -S := by
    ext i j; simp only [S, transpose_apply, submatrix_apply]; exact hA _ _
  have h1 : S.det = (-1) ^ X.card * S.det := by
    have := det_neg S; rw [Fintype.card_fin] at this; rw [← this, ← hS, det_transpose]
  by_contra hodd
  rw [← hX, Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h1
  apply hdet; linarith

end SkewRankPrincipalAux

open Matrix in
theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : A.transpose = -A) :
    Even A.rank ∧
    (∃ S : Finset (Fin n), S.card = A.rank ∧
      (A.submatrix (fun i : S => i.val) (fun i : S => i.val)).det ≠ 0) ∧
    (∀ S : Finset (Fin n),
      (A.submatrix (fun i : S => i.val) (fun i : S => i.val)).det ≠ 0 → S.card ≤ A.rank) := by
  classical
  have hS : SkewRankPrincipalAux.Skew A := by
    intro i j
    have := congrFun (congrFun hA i) j
    simpa [transpose_apply] using this
  refine ⟨SkewRankPrincipalAux.rank_even hS, ?_, ?_⟩
  · obtain ⟨X, hX, hdet⟩ := SkewRankPrincipalAux.exists_nonsing_principal hS
    refine ⟨X, hX, ?_⟩
    have e : Fin X.card ≃ X := (X.orderIsoOfFin rfl).toEquiv
    have hrw : A.submatrix (fun k => X.orderEmbOfFin rfl k) (fun k => X.orderEmbOfFin rfl k) =
        (A.submatrix (fun i : X => i.val) (fun i : X => i.val)).submatrix
          (X.orderIsoOfFin rfl).toEquiv (X.orderIsoOfFin rfl).toEquiv := by
      ext i j; simp [Finset.coe_orderIsoOfFin_apply]
    rw [hrw, det_submatrix_equiv_self] at hdet
    exact hdet
  · intro S hdet
    have hu : IsUnit (A.submatrix (fun i : S => i.val) (fun i : S => i.val)) :=
      (isUnit_iff_isUnit_det _).2 (Ne.isUnit hdet)
    have h1 := rank_of_isUnit _ hu
    rw [Fintype.card_coe] at h1
    rw [← h1]
    exact rank_submatrix_le _ _ _
