-- Prove2me | solution 1 for ShrinkingUCB.delta_antitone
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:19:31.101097+00:00
-- url     : https://prove2.me/submissions/2c47b12b-40a8-4ad0-a5f6-21505388b99b

import Definitions.hex_0a.hex_f3.Def_ShrinkingUCB_ConfidenceBounds

open ShrinkingUCB

namespace ShrinkingUCBAux

open Matrix

theorem sym {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) : Rᵀ = R := by
  have h := hR.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem mulVec_eq_vecMul {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef)
    (x : Fin d → ℝ) : R *ᵥ x = x ᵥ* R := by
  have h := Matrix.mulVec_transpose R x
  rwa [sym R hR] at h

theorem outer_mulVec {d : ℕ} (u v w : Fin d → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  simp

theorem cross {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x v : Fin d → ℝ) :
    x ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ (R *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← mulVec_eq_vecMul R hR, dotProduct_comm]

theorem expand {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x v : Fin d → ℝ)
    (t : ℝ) :
    (v + t • x) ⬝ᵥ (R *ᵥ (v + t • x)) =
      v ⬝ᵥ (R *ᵥ v) + 2 * t * (v ⬝ᵥ (R *ᵥ x)) + t ^ 2 * (x ⬝ᵥ (R *ᵥ x)) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    cross R hR x v]
  ring

theorem nonneg_qf {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (y : Fin d → ℝ) :
    0 ≤ y ⬝ᵥ (R *ᵥ y) := by
  have h := hR.posSemidef.dotProduct_mulVec_nonneg y
  simpa using h

theorem inv_anti {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (hle : ∀ y : Fin d → ℝ, y ⬝ᵥ (A *ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y)) (x : Fin d → ℝ) :
    x ⬝ᵥ (B⁻¹ *ᵥ x) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  have hdA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hdB : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hAz : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdA, Matrix.one_mulVec]
  have hBy : B *ᵥ (B⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdB, Matrix.one_mulVec]
  have h0 := nonneg_qf A hA (A⁻¹ *ᵥ x + (-1 : ℝ) • (B⁻¹ *ᵥ x))
  rw [expand A hA, cross A hA (A⁻¹ *ᵥ x) (B⁻¹ *ᵥ x), hAz] at h0
  have h1 := hle (B⁻¹ *ᵥ x)
  rw [hBy] at h1
  rw [dotProduct_comm x (B⁻¹ *ᵥ x), dotProduct_comm x (A⁻¹ *ᵥ x)]
  linarith

theorem outer_qf {d : ℕ} (u y : Fin d → ℝ) : 0 ≤ y ⬝ᵥ (Matrix.vecMulVec u u *ᵥ y) := by
  rw [outer_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm y u]
  exact mul_self_nonneg _

theorem outer_psd {d : ℕ} (u : Fin d → ℝ) : (Matrix.vecMulVec u u).PosSemidef := by
  have := Matrix.posSemidef_vecMulVec_self_star u
  simpa using this

theorem pd_add_sum {d N : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef)
    (x : Fin N → Fin d → ℝ) (S : Finset (Fin N)) :
    (A + ∑ i ∈ S, Matrix.vecMulVec (x i) (x i)).PosDef := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hA
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, add_comm (Matrix.vecMulVec (x a) (x a)), ← add_assoc]
    exact ih.add_posSemidef (outer_psd (x a))

theorem sel_succ {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k : ℕ) :
    (selections I tb α s (k + 1)).A = (selections I tb α s k).A +
        Matrix.vecMulVec (I.x (nextPick I tb α s (selections I tb α s k)))
          (I.x (nextPick I tb α s (selections I tb α s k))) ∧
      (selections I tb α s (k + 1)).sel = (selections I tb α s k).sel ++
        [nextPick I tb α s (selections I tb α s k)] := ⟨rfl, rfl⟩

theorem sel_pd {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (hs : s.A.PosDef) (k : ℕ) : (selections I tb α s k).A.PosDef := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [(sel_succ I tb α s k).1]
    exact ih.add_posSemidef (outer_psd _)

theorem sel_mono {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k m : ℕ) (y : Fin d → ℝ) :
    y ⬝ᵥ ((selections I tb α s k).A *ᵥ y) ≤ y ⬝ᵥ ((selections I tb α s (k + m)).A *ᵥ y) := by
  induction m with
  | zero => exact le_refl _
  | succ m ih =>
    have e : k + (m + 1) = (k + m) + 1 := rfl
    rw [e, (sel_succ I tb α s (k + m)).1, Matrix.add_mulVec, dotProduct_add]
    linarith [outer_qf (I.x (nextPick I tb α s (selections I tb α s (k + m)))) y]

theorem sel_sum {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k : ℕ) (hk : k ≤ N) :
    (selections I tb α s k).sel.toFinset.card = k ∧
      (selections I tb α s k).A = s.A + ∑ i ∈ (selections I tb α s k).sel.toFinset,
        Matrix.vecMulVec (I.x i) (I.x i) := by
  classical
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    show s.A = s.A + ∑ i ∈ ([] : List (Fin N)).toFinset, _
    simp
  | succ k ih =>
    obtain ⟨hc, hA⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨eA, eS⟩ := sel_succ I tb α s k
    have hne : (Finset.univ \ (selections I tb α s k).sel.toFinset).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have hsub : (Finset.univ : Finset (Fin N)) ⊆ (selections I tb α s k).sel.toFinset :=
        Finset.sdiff_eq_empty_iff_subset.mp he
      have := Finset.card_le_card hsub
      rw [hc, Finset.card_univ, Fintype.card_fin] at this
      omega
    have hmem : nextPick I tb α s (selections I tb α s k) ∈
        Finset.univ \ (selections I tb α s k).sel.toFinset := by
      obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _
        (score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b)) hne
      have harg : (argmaxOn (score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b))
          (Finset.univ \ (selections I tb α s k).sel.toFinset)).Nonempty := by
        refine ⟨i, ?_⟩
        unfold argmaxOn
        exact Finset.mem_filter.mpr ⟨hi, hmax⟩
      have h := tb.choose_mem s.hist (selections I tb α s k).sel _ harg
      unfold argmaxOn at h
      exact (Finset.mem_filter.mp h).1
    have hnot : nextPick I tb α s (selections I tb α s k) ∉
        (selections I tb α s k).sel.toFinset := (Finset.mem_sdiff.mp hmem).2
    have hfin : (selections I tb α s (k + 1)).sel.toFinset =
        insert (nextPick I tb α s (selections I tb α s k))
          (selections I tb α s k).sel.toFinset := by
      rw [eS]
      ext a
      simp [or_comm]
    refine ⟨?_, ?_⟩
    · rw [hfin, Finset.card_insert_of_notMem hnot, hc]
    · rw [hfin, Finset.sum_insert hnot, eA, hA]
      abel

theorem run_pd {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ) (K : ℕ)
    (o : OutcomeTable N) (t : ℕ) : (runState I tb α K o t).A.PosDef := by
  induction t with
  | zero => exact Matrix.PosDef.one
  | succ t ih => exact pd_add_sum _ ih I.x _

end ShrinkingUCBAux

theorem solution {d N : ℕ} (K : ℕ) (hKN : K ≤ N) (I : LinearSemiBandit d N) (tb : TieBreak N)
    (α : ℝ) (o : OutcomeTable N) (t : ℕ) (ht : 1 ≤ t) (k : ℕ) (hk : k ∈ Finset.Icc 1 K)
    (i : Fin N) :
    Delta I tb α K o (t + 1) 0 i ≤ Delta I tb α K o t (k - 1) i := by
  open ShrinkingUCBAux in
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hk' := Finset.mem_Icc.mp hk
  have hs := run_pd I tb α K o t'
  have hB : innerA I tb α K o (t' + 1 + 1) 0 =
      (selections I tb α (runState I tb α K o t') K).A := by
    rw [(sel_sum I tb α (runState I tb α K o t') K hKN).2]
    rfl
  have hA : innerA I tb α K o (t' + 1) (k - 1) =
      (selections I tb α (runState I tb α K o t') (k - 1)).A := rfl
  unfold Delta
  rw [hB, hA]
  apply Real.sqrt_le_sqrt
  apply inv_anti _ _ (sel_pd I tb α _ hs _) (sel_pd I tb α _ hs _)
  intro y
  have := sel_mono I tb α (runState I tb α K o t') (k - 1) (K - (k - 1)) y
  rwa [show k - 1 + (K - (k - 1)) = K by omega] at this
