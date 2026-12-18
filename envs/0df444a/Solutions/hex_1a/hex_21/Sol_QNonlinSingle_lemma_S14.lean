-- Prove2me | solution 1 for QNonlinSingle.lemma_S14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:14:29.982122+00:00
-- url     : https://prove2.me/submissions/34f64c59-b764-469e-a3a1-0d8be59dcc5d

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_8c.hex_9c.Def_QNonlinSingle_PCE
open MeasureTheory Matrix
open scoped ComplexOrder

open QNonlinSingle
open RandomGateDesign.MasterBound

namespace LemmaS14Aux

/-- Greedy grouping of positive weights `≤ c` into consecutive blocks; the blocks are listed with
the (possibly light) open block first, and every other block has weight in `[θ, θ + c)`. -/
lemma greedy {α : Type} [DecidableEq α] (ν : α → ℝ) (θ c : ℝ) (L : List α)
    (hnd : L.Nodup) (hν : ∀ i ∈ L, 0 < ν i ∧ ν i ≤ c) (hθ : 0 < θ) :
    ∃ BL : List (Finset α),
      (∀ B ∈ BL, B ⊆ L.toFinset ∧ B.Nonempty ∧ ∑ i ∈ B, ν i < θ + c) ∧
      (∀ i ∈ L, ∃ B ∈ BL, i ∈ B) ∧ BL.Pairwise Disjoint ∧
      (∀ B ∈ BL.tail, θ ≤ ∑ i ∈ B, ν i) := by
  induction L with
  | nil => exact ⟨[], by simp, by simp, List.Pairwise.nil, by simp⟩
  | cons x L ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hxL, hnd'⟩ := hnd
    have hν' : ∀ i ∈ L, 0 < ν i ∧ ν i ≤ c := fun i hi => hν i (List.mem_cons_of_mem _ hi)
    have hx := hν x List.mem_cons_self
    obtain ⟨BL, h1, h2, h3, h4⟩ := ih hnd' hν'
    have hsub : L.toFinset ⊆ (x :: L).toFinset := by
      intro i hi; simp only [List.mem_toFinset] at hi ⊢; exact List.mem_cons_of_mem _ hi
    have hxnot : ∀ B ∈ BL, x ∉ B := by
      intro B hB hxB
      exact hxL (List.mem_toFinset.1 ((h1 B hB).1 hxB))
    cases BL with
    | nil =>
      have hL : L = [] := by
        rcases L with _ | ⟨y, L'⟩
        · rfl
        · obtain ⟨B, hB, -⟩ := h2 y List.mem_cons_self
          simp at hB
      subst hL
      refine ⟨[{x}], ?_, ?_, ?_, ?_⟩
      · intro B hB
        simp only [List.mem_singleton] at hB
        subst hB
        refine ⟨by simp, by simp, ?_⟩
        simp only [Finset.sum_singleton]; linarith [hx.2]
      · intro i hi
        simp only [List.mem_singleton] at hi
        exact ⟨{x}, by simp, by simp [hi]⟩
      · exact List.pairwise_singleton _ _
      · simp
    | cons B0 rest =>
      by_cases hW : ∑ i ∈ B0, ν i < θ
      · refine ⟨insert x B0 :: rest, ?_, ?_, ?_, ?_⟩
        · intro B hB
          rcases List.mem_cons.1 hB with rfl | hB
          · refine ⟨?_, Finset.insert_nonempty _ _, ?_⟩
            · intro i hi
              rcases Finset.mem_insert.1 hi with rfl | hi
              · simp
              · exact hsub ((h1 B0 List.mem_cons_self).1 hi)
            · rw [Finset.sum_insert (hxnot B0 List.mem_cons_self)]
              linarith [hx.2]
          · obtain ⟨hs, hne, hw⟩ := h1 B (List.mem_cons_of_mem _ hB)
            exact ⟨hs.trans hsub, hne, hw⟩
        · intro i hi
          rcases List.mem_cons.1 hi with rfl | hi
          · exact ⟨insert i B0, List.mem_cons_self, Finset.mem_insert_self _ _⟩
          · obtain ⟨B, hB, hiB⟩ := h2 i hi
            rcases List.mem_cons.1 hB with rfl | hB
            · exact ⟨insert x B, List.mem_cons_self, Finset.mem_insert_of_mem hiB⟩
            · exact ⟨B, List.mem_cons_of_mem _ hB, hiB⟩
        · rw [List.pairwise_cons] at h3 ⊢
          refine ⟨?_, h3.2⟩
          intro B hB
          rw [Finset.disjoint_insert_left]
          exact ⟨hxnot B (List.mem_cons_of_mem _ hB), h3.1 B hB⟩
        · simpa using h4
      · push Not at hW
        refine ⟨{x} :: B0 :: rest, ?_, ?_, ?_, ?_⟩
        · intro B hB
          rcases List.mem_cons.1 hB with rfl | hB
          · refine ⟨by simp, by simp, ?_⟩
            simp only [Finset.sum_singleton]; linarith [hx.2]
          · obtain ⟨hs, hne, hw⟩ := h1 B hB
            exact ⟨hs.trans hsub, hne, hw⟩
        · intro i hi
          rcases List.mem_cons.1 hi with rfl | hi
          · exact ⟨{i}, List.mem_cons_self, Finset.mem_singleton_self _⟩
          · obtain ⟨B, hB, hiB⟩ := h2 i hi
            exact ⟨B, List.mem_cons_of_mem _ hB, hiB⟩
        · rw [List.pairwise_cons]
          refine ⟨?_, h3⟩
          intro B hB
          rw [Finset.disjoint_singleton_left]
          exact hxnot B hB
        · intro B hB
          simp only [List.tail_cons] at hB
          rcases List.mem_cons.1 hB with rfl | hB
          · exact hW
          · exact h4 B (by simpa using hB)

end LemmaS14Aux

open LemmaS14Aux

theorem solution (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (lam : ℝ) (ψ : Fin (2 ^ n) → ℂ) (mu : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu ≤ 1) (hρ : IsGappedState ρ lam ψ mu) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (σ : Fin m → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      (m : ℝ) ≤ 3 / mu ∧
      (∀ j, IsDensity (σ j)) ∧
      (∀ i j, i ≠ j → (σ i * σ j).trace = 0) ∧
      (∀ j, σ j *ᵥ ψ = 0) ∧
      ρ = (lam : ℂ) • vecMulVec ψ (star ψ) + ∑ j, (w j : ℂ) • σ j ∧
      (∀ j : Fin m, (j : ℕ) + 1 < m → mu / 3 ≤ w j ∧ w j ≤ lam - mu / 3) ∧
      (∀ j : Fin m, (j : ℕ) + 1 = m → 0 < w j ∧ w j ≤ lam - mu / 3) := by
  obtain ⟨hden, hψn, hρψ, hgap⟩ := hρ
  set P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := vecMulVec ψ (star ψ) with hP
  set R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := ρ - (lam : ℂ) • P with hR
  have hRh : R.IsHermitian := by
    have h1 : ρ.IsHermitian := hden.1.isHermitian
    have h2 : P.IsHermitian := (posSemidef_vecMulVec_self_star ψ).isHermitian
    unfold Matrix.IsHermitian at h1 h2 ⊢
    rw [hR, conjTranspose_sub, conjTranspose_smul, h1, h2, Complex.star_def, Complex.conj_ofReal]
  set ν : Fin (2 ^ n) → ℝ := hRh.eigenvalues with hν
  set U := hRh.eigenvectorUnitary with hU
  set e : Fin (2 ^ n) → Fin (2 ^ n) → ℂ := fun i x => (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) x i
    with he
  set E : Fin (2 ^ n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := fun i => vecMulVec (e i) (star (e i))
    with hE
  -- eigenvector equation
  have hRe : ∀ i, R *ᵥ e i = ((ν i : ℝ) : ℂ) • e i := by
    intro i
    have h := hRh.mulVec_eigenvectorBasis i
    have hei : e i = ⇑(hRh.eigenvectorBasis i) := by
      funext x; simp [he, hU, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [hei, h]
    funext x
    simp [Pi.smul_apply, Complex.real_smul, hν]
  -- orthonormality
  have horth : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0 := by
    intro i j
    have hUU : star (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
    have h := congrFun (congrFun hUU i) j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h
    simpa [dotProduct, he] using h
  -- spectral decomposition of `R`
  have hdec : R = ∑ i, ((ν i : ℝ) : ℂ) • E i := by
    have hUU : (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
        star (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
    have hcol : ∀ i x, ∑ k, R x k * e i k = ((ν i : ℝ) : ℂ) * e i x := by
      intro i x
      have h := congrFun (hRe i) x
      simpa [mulVec, dotProduct] using h
    ext x y
    have h0 : R x y = (R * ((U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
        star (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))) x y := by rw [hUU, Matrix.mul_one]
    rw [h0]
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.sum_apply, Matrix.smul_apply, hE,
      vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h := hcol i x
    simp only [he] at h
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, h]
  -- `Pψ = ψ`, `Rψ = 0`
  have hPψ : P *ᵥ ψ = ψ := by
    funext x
    have : (P *ᵥ ψ) x = ψ x * (star ψ ⬝ᵥ ψ) := by
      simp only [hP, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      ring
    rw [this, hψn, mul_one]
  have hRψ : R *ᵥ ψ = 0 := by
    rw [hR, sub_mulVec, smul_mulVec, hPψ, hρψ, sub_self]
  -- eigenvectors with nonzero eigenvalue are orthogonal to `ψ`
  have hortψ : ∀ i, ν i ≠ 0 → star (e i) ⬝ᵥ ψ = 0 := by
    intro i hi
    have h1 : star (R *ᵥ e i) ⬝ᵥ ψ = 0 := by
      rw [star_mulVec, ← dotProduct_mulVec, hRh.eq, hRψ, dotProduct_zero]
    rw [hRe i, star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd (Complex.ofReal_eq_zero.1 h) hi
    · exact h
  have hortψ' : ∀ i, ν i ≠ 0 → star ψ ⬝ᵥ e i = 0 := by
    intro i hi
    have h := hortψ i hi
    rw [star_dotProduct] at h
    have := congrArg star h
    simpa using this
  -- eigenvalue bounds
  have hνval : ∀ i, (ν i : ℝ) = (star (e i) ⬝ᵥ (R *ᵥ e i)).re := by
    intro i
    rw [hRe i, dotProduct_smul, horth i i, if_pos rfl, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hνρ : ∀ i, ν i ≠ 0 → (ν i : ℝ) = (star (e i) ⬝ᵥ (ρ *ᵥ e i)).re := by
    intro i hi
    rw [hνval i, hR, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul]
    have hPe : P *ᵥ e i = 0 := by
      funext x
      simp only [hP, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Pi.zero_apply]
      have h := hortψ' i hi
      simp only [dotProduct, Pi.star_apply] at h
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, h, mul_zero]
    rw [hPe, dotProduct_zero, smul_zero, sub_zero]
  have hνpos : ∀ i, ν i ≠ 0 → 0 < ν i ∧ ν i ≤ lam - mu := by
    intro i hi
    have h0 : 0 ≤ ν i := by
      rw [hνρ i hi]
      exact (Complex.nonneg_iff.1 (hden.1.dotProduct_mulVec_nonneg (e i))).1
    refine ⟨lt_of_le_of_ne h0 (Ne.symm hi), ?_⟩
    rw [hνρ i hi]
    have h := hgap (e i) (hortψ' i hi)
    rw [horth i i, if_pos rfl, Complex.one_re, mul_one] at h
    exact h
  -- the trace identity `Σ ν_i = 1 - λ`
  have hEtr : ∀ i, (E i).trace = 1 := by
    intro i
    rw [hE]
    simp only
    rw [trace_vecMulVec, dotProduct_comm, horth i i, if_pos rfl]
  have hsumν : ∑ i, ν i = 1 - lam := by
    have h1 : R.trace = 1 - (lam : ℂ) := by
      rw [hR, trace_sub, trace_smul, hden.2, hP, trace_vecMulVec, dotProduct_comm, hψn,
        smul_eq_mul, mul_one]
    have h2 : R.trace = ∑ i, ((ν i : ℝ) : ℂ) := by
      rw [hdec, trace_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [trace_smul, hEtr i, smul_eq_mul, mul_one]
    have h3 : ((∑ i, ν i : ℝ) : ℂ) = ((1 - lam : ℝ) : ℂ) := by
      push_cast; rw [← h2, h1]
    exact_mod_cast h3
  -- greedy grouping of the nonzero eigenvalues
  set J : Finset (Fin (2 ^ n)) := Finset.univ.filter (fun i => ν i ≠ 0) with hJ
  have hθ : 0 < mu / 3 := by positivity
  obtain ⟨BL, h1, h2, h3, h4⟩ := greedy ν (mu / 3) (lam - mu) J.toList (Finset.nodup_toList J)
    (fun i hi => hνpos i (Finset.mem_filter.1 (Finset.mem_toList.1 hi)).2) hθ
  rw [Finset.toList_toFinset] at h1
  have hνJ : ∀ i ∉ J, ν i = 0 := by
    intro i hi
    by_contra h
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hRJ : R = ∑ i ∈ J, ((ν i : ℝ) : ℂ) • E i := by
    rw [hdec]
    symm
    apply Finset.sum_subset (Finset.subset_univ J)
    intro i _ hi
    rw [hνJ i hi]; simp
  cases BL with
  | nil =>
    have hJe : J = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      obtain ⟨B, hB, -⟩ := h2 i (Finset.mem_toList.2 hi)
      simp at hB
    refine ⟨0, fun _ => 0, fun _ => 0, by simp; positivity, fun j => j.elim0, fun i => i.elim0,
      fun j => j.elim0, ?_, fun j => j.elim0, fun j => j.elim0⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have h0 : R = 0 := by rw [hRJ, hJe, Finset.sum_empty]
    rw [hR] at h0
    exact sub_eq_zero.1 h0
  | cons B0 rest =>
    set BR := (B0 :: rest).reverse with hBR
    have hBRlen : BR.length = rest.length + 1 := by simp [hBR]
    set B : Fin (rest.length + 1) → Finset (Fin (2 ^ n)) :=
      fun j => BR[(j : ℕ)]'(by rw [hBRlen]; exact j.isLt) with hB
    have hmemB : ∀ j, B j ∈ B0 :: rest := by
      intro j
      exact List.mem_reverse.1 (List.getElem_mem _)
    have hpairBR : BR.Pairwise Disjoint := by
      rw [hBR, List.pairwise_reverse]
      exact h3.imp (fun h => h.symm)
    have hdisj : ∀ j k : Fin (rest.length + 1), j ≠ k → Disjoint (B j) (B k) := by
      intro j k hjk
      have hjk' : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
      rcases lt_or_gt_of_ne hjk' with h | h
      · exact List.pairwise_iff_getElem.1 hpairBR j k _ _ h
      · exact (List.pairwise_iff_getElem.1 hpairBR k j _ _ h).symm
    have htail : ∀ j : Fin (rest.length + 1), (j : ℕ) + 1 < rest.length + 1 → B j ∈ rest := by
      intro j hj
      have hj' : (j : ℕ) < rest.reverse.length := by simp; omega
      have hBj : B j = rest.reverse[(j : ℕ)]'hj' := by
        simp only [hB, hBR, List.reverse_cons]
        exact List.getElem_append_left hj'
      rw [hBj]
      exact List.mem_reverse.1 (List.getElem_mem _)
    have hcover : ∀ i ∈ J, ∃ j, i ∈ B j := by
      intro i hi
      obtain ⟨B', hB', hiB'⟩ := h2 i (Finset.mem_toList.2 hi)
      have hB'r : B' ∈ BR := List.mem_reverse.2 hB'
      obtain ⟨k, hk, hkB⟩ := List.getElem_of_mem hB'r
      refine ⟨⟨k, by rw [← hBRlen]; exact hk⟩, ?_⟩
      simp only [hB]
      rw [hkB]; exact hiB'
    have hBsub : ∀ j, B j ⊆ J := fun j => (h1 (B j) (hmemB j)).1
    have hsumB : ∀ {M : Type} [AddCommMonoid M] (g : Fin (2 ^ n) → M),
        ∑ j, ∑ i ∈ B j, g i = ∑ i ∈ J, g i := by
      intro M _ g
      rw [← Finset.sum_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩; exact hBsub j hj
        · intro hi; exact hcover i hi
      · intro j _ k _ hjk
        exact hdisj j k hjk
    set w : Fin (rest.length + 1) → ℝ := fun j => ∑ i ∈ B j, ν i with hw
    have hwpos : ∀ j, 0 < w j := by
      intro j
      obtain ⟨-, hne, -⟩ := h1 (B j) (hmemB j)
      apply Finset.sum_pos _ hne
      intro i hi
      exact (hνpos i (Finset.mem_filter.1 (hBsub j hi)).2).1
    have hwlt : ∀ j, w j < mu / 3 + (lam - mu) := fun j => (h1 (B j) (hmemB j)).2.2
    set S : Fin (rest.length + 1) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
      fun j => ∑ i ∈ B j, ((ν i : ℝ) : ℂ) • E i with hS
    set σ : Fin (rest.length + 1) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
      fun j => ((w j : ℂ))⁻¹ • S j with hσ
    have hwC : ∀ j, (w j : ℂ) ≠ 0 := fun j => by exact_mod_cast (hwpos j).ne'
    have hwσ : ∀ j, (w j : ℂ) • σ j = S j := by
      intro j
      simp only [hσ]
      rw [smul_smul, mul_inv_cancel₀ (hwC j), one_smul]
    have hEE : ∀ i k, i ≠ k → E i * E k = 0 := by
      intro i k hik
      simp only [hE]
      rw [vecMulVec_mul_vecMulVec, horth i k, if_neg hik, zero_smul]
      ext x y; simp [vecMulVec_apply]
    have hSS : ∀ a b, a ≠ b → S a * S b = 0 := by
      intro a b hab
      simp only [hS]
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro k hk
      have hik : i ≠ k := fun h => Finset.disjoint_left.1 (hdisj a b hab) hi (h ▸ hk)
      rw [Matrix.smul_mul, Matrix.mul_smul, hEE i k hik, smul_zero, smul_zero]
    refine ⟨rest.length + 1, w, σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- the number of blocks
      have hsumw : ∑ j, w j = 1 - lam := by
        simp only [hw]
        rw [hsumB ν, ← hsumν]
        apply Finset.sum_subset (Finset.subset_univ J)
        intro i _ hi; exact hνJ i hi
      have hlow : (rest.length : ℝ) * (mu / 3) ≤ ∑ j, w j := by
        rw [Fin.sum_univ_castSucc]
        have h1' : ∀ j : Fin rest.length, mu / 3 ≤ w (Fin.castSucc j) := by
          intro j
          apply h4 (B (Fin.castSucc j))
          apply htail
          simp [Fin.coe_castSucc]
        have h2' : 0 < w (Fin.last rest.length) := hwpos _
        have h3' : (rest.length : ℝ) * (mu / 3) ≤ ∑ j : Fin rest.length, w (Fin.castSucc j) := by
          calc (rest.length : ℝ) * (mu / 3) = ∑ _j : Fin rest.length, mu / 3 := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ _ := Finset.sum_le_sum (fun j _ => h1' j)
        linarith
      have hlam : mu < lam := by
        obtain ⟨-, hne, -⟩ := h1 B0 List.mem_cons_self
        obtain ⟨i, hi⟩ := hne
        have hiJ := (h1 B0 List.mem_cons_self).1 hi
        have := hνpos i (Finset.mem_filter.1 hiJ).2
        linarith [this.1, this.2]
      rw [le_div_iff₀ hmu0]
      push_cast
      nlinarith
    · -- each `σ_j` is a state
      intro j
      constructor
      · simp only [hσ, hS]
        apply Matrix.PosSemidef.smul
        · apply Matrix.posSemidef_sum
          intro i hi
          apply Matrix.PosSemidef.smul (posSemidef_vecMulVec_self_star (e i))
          exact_mod_cast (hνpos i (Finset.mem_filter.1 (hBsub j hi)).2).1.le
        · rw [← Complex.ofReal_inv]
          exact_mod_cast (inv_pos.2 (hwpos j)).le
      · simp only [hσ, hS]
        rw [trace_smul, trace_sum]
        have : ∑ i ∈ B j, (((ν i : ℝ) : ℂ) • E i).trace = (w j : ℂ) := by
          simp only [hw]
          push_cast
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [trace_smul, hEtr i, smul_eq_mul, mul_one]
        rw [this, smul_eq_mul, inv_mul_cancel₀ (hwC j)]
    · -- mutually orthogonal supports
      intro a b hab
      have h0 : σ a * σ b = 0 := by
        simp only [hσ]
        rw [Matrix.smul_mul, Matrix.mul_smul, hSS a b hab, smul_zero, smul_zero]
      rw [h0, trace_zero]
    · -- each `σ_j` annihilates `ψ`
      intro j
      simp only [hσ, hS]
      rw [smul_mulVec, sum_mulVec]
      rw [Finset.sum_eq_zero, smul_zero]
      intro i hi
      rw [smul_mulVec]
      have hi' : ν i ≠ 0 := (Finset.mem_filter.1 (hBsub j hi)).2
      have hEψ : E i *ᵥ ψ = 0 := by
        simp only [hE]
        funext x
        simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Pi.zero_apply]
        have h := hortψ i hi'
        simp only [dotProduct, Pi.star_apply] at h
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, h, mul_zero]
      rw [hEψ, smul_zero]
    · -- the decomposition
      have hsum : ∑ j, (w j : ℂ) • σ j = R := by
        simp_rw [hwσ]
        simp only [hS]
        rw [hsumB (fun i => ((ν i : ℝ) : ℂ) • E i), ← hRJ]
      rw [hsum, hR]; abel
    · -- weights of the full blocks
      intro j hj
      refine ⟨h4 (B j) (htail j hj), ?_⟩
      have := hwlt j; linarith
    · -- weight of the last block
      intro j _
      refine ⟨hwpos j, ?_⟩
      have := hwlt j; linarith
