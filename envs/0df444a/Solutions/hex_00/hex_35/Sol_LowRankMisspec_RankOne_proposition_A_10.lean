-- Prove2me | solution 1 for LowRankMisspec.RankOne.proposition_A_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:29:14.823573+00:00
-- url     : https://prove2.me/submissions/e607180a-4176-40ea-bf71-56a89f2750b1

import Mathlib
import Definitions.hex_b5.hex_86.Def_LowRankMisspec_RankOne_Laws
import Definitions.hex_e8.hex_c6.Def_LowRankMisspec_RankOne_Rank

open LowRankMisspec.RankOne

theorem lowRankMisspec_isClosed_rank_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (r : ℕ) : IsClosed {A : Matrix m n ℝ | A.rank ≤ r} := by
  let f : Matrix m n ℝ →ₗ[ℝ] ((n → ℝ) →L[ℝ] (m → ℝ)) :=
    (LinearMap.toContinuousLinearMap : ((n → ℝ) →ₗ[ℝ] (m → ℝ)) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      (Matrix.toLin' : Matrix m n ℝ ≃ₗ[ℝ] _).toLinearMap
  have hf : Continuous f := LinearMap.continuous_of_finiteDimensional f
  have hopen := (isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := n → ℝ) (F := m → ℝ) (r + 1)).preimage hf
  have heq : {A : Matrix m n ℝ | A.rank ≤ r} =
      (f ⁻¹' { g : (n → ℝ) →L[ℝ] (m → ℝ) | ((r + 1 : ℕ) : Cardinal) ≤ (g : (n → ℝ) →ₗ[ℝ] (m → ℝ)).rank })ᶜ := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, not_le]
    have h1 : ((f A : (n → ℝ) →L[ℝ] (m → ℝ)) : (n → ℝ) →ₗ[ℝ] (m → ℝ)) = A.mulVecLin := by
      rfl
    rw [h1, LinearMap.rank, ← Module.finrank_eq_rank]
    simp only [Matrix.rank]
    norm_cast
    omega
  rw [heq]
  exact hopen.isClosed_compl

theorem lowRankMisspec_isCompact_RClass {σ T r : ℕ} :
    IsCompact (LowRankMisspec.RankOne.RClass σ T r) := by
  classical
  have hK : IsCompact (Set.univ.pi fun _ : Str σ T => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply hK.of_isClosed_subset
  · have hlaw : IsClosed {Q : Str σ T → ℝ | IsLaw Q} := by
      have : {Q : Str σ T → ℝ | IsLaw Q} =
          (⋂ x, {Q | 0 ≤ Q x}) ∩ {Q | ∑ x, Q x = 1} := by
        ext Q; simp [IsLaw]
      rw [this]
      exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
        (isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)
    have hrank : IsClosed {Q : Str σ T → ℝ | drank Q ≤ r} := by
      have : {Q : Str σ T → ℝ | drank Q ≤ r} =
          ⋂ t ∈ Finset.range (T + 1), (fun Q => jointMatrix Q t) ⁻¹' {A | A.rank ≤ r} := by
        ext Q; simp [drank, Finset.sup_le_iff]
      rw [this]
      refine isClosed_biInter fun t _ => (lowRankMisspec_isClosed_rank_le r).preimage ?_
      exact continuous_pi fun f => continuous_pi fun h => continuous_apply _
    exact hlaw.inter hrank
  · rintro Q ⟨⟨h0, h1⟩, -⟩ x -
    refine ⟨h0 x, ?_⟩
    rw [← h1]
    exact Finset.single_le_sum (fun y _ => h0 y) (Finset.mem_univ x)

theorem solution {σ T r : ℕ} (hr : 1 ≤ r) (P : Str σ T → ℝ) (hP : IsLaw P) :
    ∃ Q ∈ RClass σ T r, l1 P Q = dR r P := by
  classical
  have hcard : (0 : ℝ) < Fintype.card (Str σ T) := by
    have hne : Nonempty (Str σ T) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := hP.2
      simp at this
    exact_mod_cast Fintype.card_pos
  set c : ℝ := 1 / Fintype.card (Str σ T)
  have hU : (fun _ : Str σ T => c) ∈ RClass σ T r := by
    refine ⟨⟨fun _ => by positivity, ?_⟩, ?_⟩
    · simp only [c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
    · refine Finset.sup_le fun t _ => le_trans ?_ hr
      have : jointMatrix (fun _ : Str σ T => c) t = Matrix.vecMulVec (fun _ => c) (fun _ => 1) := by
        ext f h; simp [jointMatrix, Matrix.vecMulVec_apply]
      rw [this]
      exact Matrix.rank_vecMulVec_le _ _
  have hcont : Continuous fun Q : Str σ T → ℝ => l1 P Q :=
    continuous_finsetSum _ fun x _ => (continuous_const.sub (continuous_apply x)).abs
  obtain ⟨Q, hQ, hmin⟩ := lowRankMisspec_isCompact_RClass.exists_isMinOn ⟨_, hU⟩ hcont.continuousOn
  refine ⟨Q, hQ, ?_⟩
  symm
  apply IsLeast.csInf_eq
  exact ⟨⟨Q, hQ, rfl⟩, by rintro _ ⟨Q', hQ', rfl⟩; exact hmin hQ'⟩
