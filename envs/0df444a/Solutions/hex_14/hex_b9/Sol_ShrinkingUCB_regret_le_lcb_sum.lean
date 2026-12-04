-- Prove2me | solution 1 for ShrinkingUCB.regret_le_lcb_sum
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:27:31.764586+00:00
-- url     : https://prove2.me/submissions/f6f3e066-9031-40ad-8caa-7a3f1911fe0f

import Definitions.hex_0a.hex_f3.Def_ShrinkingUCB_ConfidenceBounds
import Definitions.hex_59.hex_be.Def_ShrinkingUCB_regret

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

theorem delta_anti {d N : ℕ} (K : ℕ) (hKN : K ≤ N) (I : LinearSemiBandit d N) (tb : TieBreak N)
    (α : ℝ) (o : OutcomeTable N) (t : ℕ) (ht : 1 ≤ t) (k : ℕ) (hk : k ∈ Finset.Icc 1 K)
    (i : Fin N) :
    Delta I tb α K o (t + 1) 0 i ≤ Delta I tb α K o t (k - 1) i := by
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

theorem pick_arg {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k : ℕ) (hk : k < N) (i' : Fin N)
    (hi' : i' ∉ (selections I tb α s k).sel.toFinset) :
    score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b) i' ≤
      score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b)
        (nextPick I tb α s (selections I tb α s k)) := by
  classical
  have hc := (sel_sum I tb α s k hk.le).1
  have hne : (Finset.univ \ (selections I tb α s k).sel.toFinset).Nonempty :=
    ⟨i', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi'⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _
    (score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b)) hne
  have harg : (argmaxOn (score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b))
      (Finset.univ \ (selections I tb α s k).sel.toFinset)).Nonempty := by
    refine ⟨i, ?_⟩
    unfold argmaxOn
    exact Finset.mem_filter.mpr ⟨hi, hmax⟩
  have h := tb.choose_mem s.hist (selections I tb α s k).sel _ harg
  unfold argmaxOn at h
  exact (Finset.mem_filter.mp h).2 i' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi'⟩)

theorem sel_subset {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k m : ℕ) :
    (selections I tb α s k).sel.toFinset ⊆ (selections I tb α s (k + m)).sel.toFinset := by
  classical
  induction m with
  | zero => exact Finset.Subset.refl _
  | succ m ih =>
    have e : k + (m + 1) = (k + m) + 1 := rfl
    rw [e, (sel_succ I tb α s (k + m)).2, List.toFinset_append]
    exact ih.trans Finset.subset_union_left

theorem eq56 {d N : ℕ} (K T : ℕ) (hKN : K ≤ N) (I : LinearSemiBandit d N) (tb : TieBreak N)
    {α : ℝ} (hα : 0 ≤ α) (o : OutcomeTable N) (Sstar : Finset (Fin N))
    (h4 : ConfidenceHolds I tb α K o T) (t : ℕ) (ht : t ∈ Finset.Icc 1 T) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 K) :
    (pick I tb α K o t k ∉ Sstar → ∀ istar ∈ Sstar \ offered I tb α K o t,
        I.μ istar - I.μ (pick I tb α K o t k) ≤
          LCB I tb α K o (t + 1) istar - LCB I tb α K o t istar +
            2 * α * Delta I tb α K o t (k - 1) (pick I tb α K o t k)) ∧
      (pick I tb α K o t k ∈ Sstar →
        0 ≤ LCB I tb α K o (t + 1) (pick I tb α K o t k) -
            LCB I tb α K o t (pick I tb α K o t k) +
          2 * α * Delta I tb α K o t (k - 1) (pick I tb α K o t k)) := by
  classical
  have ht' := Finset.mem_Icc.mp ht
  have hk' := Finset.mem_Icc.mp hk
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hanti : ∀ i, Delta I tb α K o (t' + 1 + 1) 0 i ≤ Delta I tb α K o (t' + 1) k' i :=
    fun i => delta_anti K hKN I tb α o (t' + 1) ht'.1 (k' + 1) hk i
  have hU : ∀ t i, UCB I tb α K o t i = LCB I tb α K o t i + 2 * α * Delta I tb α K o t 0 i := by
    intro t i
    unfold UCB LCB
    ring
  have hc1 := h4 (t' + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hc2 := h4 (t' + 1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hscore : ∀ i, score I α (runState I tb α K o t').A
      (selections I tb α (runState I tb α K o t') k').A
      ((runState I tb α K o t').A⁻¹ *ᵥ (runState I tb α K o t').b) i =
      LCB I tb α K o (t' + 1) i + 2 * α * Delta I tb α K o (t' + 1) k' i := fun i => rfl
  have hpick : pick I tb α K o (t' + 1) (k' + 1) =
      nextPick I tb α (runState I tb α K o t')
        (selections I tb α (runState I tb α K o t') k') := rfl
  constructor
  · intro _ istar hi
    have hi' : istar ∉ (selections I tb α (runState I tb α K o t') k').sel.toFinset := by
      intro h
      have hsub := sel_subset I tb α (runState I tb α K o t') k' (K - k') h
      rw [show k' + (K - k') = K by omega] at hsub
      exact (Finset.mem_sdiff.mp hi).2 hsub
    have harg := pick_arg I tb α (runState I tb α K o t') k' (by omega) istar hi'
    rw [hscore, hscore, ← hpick] at harg
    have h1 := (hc2 istar).2
    rw [hU] at h1
    have h2 := mul_le_mul_of_nonneg_left (hanti istar) hα
    have h3 := (hc1 (pick I tb α K o (t' + 1) (k' + 1))).1
    linarith
  · intro _
    have h1 := (hc2 (pick I tb α K o (t' + 1) (k' + 1))).2
    rw [hU] at h1
    have h2 := mul_le_mul_of_nonneg_left (hanti (pick I tb α K o (t' + 1) (k' + 1))) hα
    have h3 := (hc1 (pick I tb α K o (t' + 1) (k' + 1))).1
    linarith

theorem sel_succ' {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k : ℕ) :
    (selections I tb α s (k + 1)).sel = (selections I tb α s k).sel ++
        [nextPick I tb α s (selections I tb α s k)] := rfl

theorem sel_enum {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k : ℕ) (hk : k ≤ N) :
    (selections I tb α s k).sel.toFinset.card = k ∧
      ∀ h : Fin N → ℝ, ∑ i ∈ (selections I tb α s k).sel.toFinset, h i =
        ∑ m ∈ Finset.Icc 1 k, h (nextPick I tb α s (selections I tb α s (m - 1))) := by
  classical
  induction k with
  | zero =>
    refine ⟨rfl, fun h => ?_⟩
    show ∑ i ∈ ([] : List (Fin N)).toFinset, h i = _
    simp
  | succ k ih =>
    obtain ⟨hc, hsum⟩ := ih (Nat.le_of_succ_le hk)
    have eS := sel_succ' I tb α s k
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
    refine ⟨?_, fun h => ?_⟩
    · rw [hfin, Finset.card_insert_of_notMem hnot, hc]
    · rw [hfin, Finset.sum_insert hnot, hsum h, Finset.sum_Icc_succ_top (by omega)]
      simp only [Nat.add_sub_cancel]
      ring

theorem diff_id {N : ℕ} (S O : Finset (Fin N)) (μ : Fin N → ℝ) :
    ∑ i ∈ S, μ i - ∑ i ∈ O, μ i = ∑ i ∈ S \ O, μ i - ∑ i ∈ O \ S, μ i := by
  classical
  have h1 := Finset.sum_filter_add_sum_filter_not S (fun i => i ∈ O) μ
  have h2 := Finset.sum_filter_add_sum_filter_not O (fun i => i ∈ S) μ
  have e1 : S.filter (fun i => ¬ i ∈ O) = S \ O := by
    ext i; simp [Finset.mem_sdiff]
  have e2 : O.filter (fun i => ¬ i ∈ S) = O \ S := by
    ext i; simp [Finset.mem_sdiff]
  have e3 : S.filter (fun i => i ∈ O) = O.filter (fun i => i ∈ S) := by
    ext i; simp [and_comm]
  rw [e1, e3] at h1
  rw [e2] at h2
  linarith

theorem comb {N K : ℕ} (S O : Finset (Fin N)) (hS : S.card = K) (hO : O.card = K)
    (μ G : Fin N → ℝ) (P : ℕ → Fin N) (W : ℕ → ℝ) (hW : ∀ k ∈ Finset.Icc 1 K, 0 ≤ W k)
    (henum : ∀ h : Fin N → ℝ, ∑ i ∈ O, h i = ∑ k ∈ Finset.Icc 1 K, h (P k))
    (e : ∀ k ∈ Finset.Icc 1 K, (P k ∉ S → ∀ istar ∈ S \ O, μ istar - μ (P k) ≤ G istar + W k) ∧
      (P k ∈ S → 0 ≤ G (P k) + W k)) :
    ∑ i ∈ S, μ i - ∑ i ∈ O, μ i ≤ ∑ i ∈ S, G i + ∑ k ∈ Finset.Icc 1 K, W k := by
  classical
  have hcard : (O \ S).card = (S \ O).card := by
    have h1 := Finset.card_sdiff_add_card_inter S O
    have h2 := Finset.card_sdiff_add_card_inter O S
    rw [Finset.inter_comm] at h2
    omega
  have filt : ∀ h : Fin N → ℝ, ∑ i ∈ O \ S, h i =
      ∑ k ∈ Finset.Icc 1 K, (if P k ∉ S then h (P k) else 0) := by
    intro h
    have := henum (fun i => if i ∉ S then h i else 0)
    rw [← this, ← Finset.sum_filter]
    congr 1
    ext i
    simp [Finset.mem_sdiff]
  have filt2 : ∀ h : Fin N → ℝ, ∑ i ∈ S.filter (fun i => i ∈ O), h i =
      ∑ k ∈ Finset.Icc 1 K, (if P k ∈ S then h (P k) else 0) := by
    intro h
    have := henum (fun i => if i ∈ S then h i else 0)
    rw [← this, ← Finset.sum_filter]
    congr 1
    ext i
    simp [and_comm]
  have cnt : ∑ k ∈ Finset.Icc 1 K, (if P k ∉ S then (1 : ℝ) else 0) = ((S \ O).card : ℝ) := by
    rw [← filt (fun _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hI : ((S \ O).card : ℝ) * (∑ i ∈ S \ O, μ i - ∑ i ∈ O \ S, μ i) ≤
      ((S \ O).card : ℝ) * (∑ i ∈ S \ O, G i + ∑ k ∈ Finset.Icc 1 K, (if P k ∉ S then W k else 0)) := by
    have hpt : ∀ istar ∈ S \ O, μ istar * ((S \ O).card : ℝ) -
        ∑ k ∈ Finset.Icc 1 K, (if P k ∉ S then μ (P k) else 0) ≤
        G istar * ((S \ O).card : ℝ) + ∑ k ∈ Finset.Icc 1 K, (if P k ∉ S then W k else 0) := by
      intro istar hi
      rw [← cnt, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      by_cases hp : P k ∉ S
      · simp only [if_pos hp]
        have := (e k hk).1 hp istar hi
        linarith
      · simp only [if_neg hp]
        simp
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      ← Finset.sum_mul, ← Finset.sum_mul, nsmul_eq_mul, nsmul_eq_mul] at hsum
    rw [filt μ]
    calc ((S \ O).card : ℝ) * (∑ i ∈ S \ O, μ i - ∑ k ∈ Finset.Icc 1 K, (if P k ∉ S then μ (P k) else 0))
        = (∑ i ∈ S \ O, μ i) * ((S \ O).card : ℝ) -
          ((S \ O).card : ℝ) * ∑ k ∈ Finset.Icc 1 K, (if P k ∉ S then μ (P k) else 0) := by ring
      _ ≤ _ := hsum
      _ = _ := by ring
  have hI' : ∑ i ∈ S \ O, μ i - ∑ i ∈ O \ S, μ i ≤
      ∑ i ∈ S \ O, G i + ∑ k ∈ Finset.Icc 1 K, (if P k ∉ S then W k else 0) := by
    rcases Nat.eq_zero_or_pos (S \ O).card with h0 | hpos
    · have hA : S \ O = ∅ := Finset.card_eq_zero.mp h0
      have hB : O \ S = ∅ := Finset.card_eq_zero.mp (hcard.trans h0)
      rw [hA, hB, Finset.sum_empty, Finset.sum_empty, sub_zero, zero_add]
      refine Finset.sum_nonneg fun k hk => ?_
      split_ifs
      · exact le_refl _
      · exact hW k hk
    · exact le_of_mul_le_mul_left hI (by exact_mod_cast hpos)
  have hII : 0 ≤ ∑ i ∈ S.filter (fun i => i ∈ O), G i +
      ∑ k ∈ Finset.Icc 1 K, (if P k ∈ S then W k else 0) := by
    rw [filt2 G, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun k hk => ?_
    by_cases hp : P k ∈ S
    · simp only [if_pos hp]
      exact (e k hk).2 hp
    · simp only [if_neg hp]
      norm_num
  have hG : ∑ i ∈ S, G i = ∑ i ∈ S.filter (fun i => i ∈ O), G i + ∑ i ∈ S \ O, G i := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i ∈ O) G]
    congr 2
    ext i
    simp [Finset.mem_sdiff]
  have hWs : ∑ k ∈ Finset.Icc 1 K, W k =
      ∑ k ∈ Finset.Icc 1 K, (if P k ∉ S then W k else 0) +
        ∑ k ∈ Finset.Icc 1 K, (if P k ∈ S then W k else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp : P k ∈ S <;> simp [hp]
  rw [diff_id]
  linarith

end ShrinkingUCBAux

theorem solution {d N : ℕ} (K T : ℕ) (hKN : K ≤ N) (I : LinearSemiBandit d N) (tb : TieBreak N)
    {α : ℝ} (hα : 0 ≤ α) (o : OutcomeTable N) (Sstar : Finset (Fin N)) (hS : Sstar.card = K)
    (h4 : ConfidenceHolds I tb α K o T) :
    regret I tb α K Sstar T o ≤
      ∑ i ∈ Sstar, (LCB I tb α K o (T + 1) i - LCB I tb α K o 1 i) +
        ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 1 K,
          2 * α * Delta I tb α K o t (k - 1) (pick I tb α K o t k) := by
  classical
  open ShrinkingUCBAux in
  have tele : ∀ (L : ℕ → ℝ) (T : ℕ), ∑ t ∈ Finset.Icc 1 T, (L (t + 1) - L t) = L (T + 1) - L 1 := by
    intro L T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      ring
  have per : ∀ t ∈ Finset.Icc 1 T, ∑ i ∈ Sstar, I.μ i - ∑ i ∈ offered I tb α K o t, I.μ i ≤
      ∑ i ∈ Sstar, (LCB I tb α K o (t + 1) i - LCB I tb α K o t i) +
        ∑ k ∈ Finset.Icc 1 K, 2 * α * Delta I tb α K o t (k - 1) (pick I tb α K o t k) := by
    intro t ht
    obtain ⟨hcO, henum⟩ := sel_enum I tb α (runState I tb α K o (t - 1)) K hKN
    exact comb Sstar (offered I tb α K o t) hS hcO I.μ
      (fun i => LCB I tb α K o (t + 1) i - LCB I tb α K o t i)
      (fun k => pick I tb α K o t k)
      (fun k => 2 * α * Delta I tb α K o t (k - 1) (pick I tb α K o t k))
      (fun k _ => mul_nonneg (mul_nonneg zero_le_two hα) (Real.sqrt_nonneg _))
      henum
      (fun k hk => eq56 K T hKN I tb hα o Sstar h4 t ht k hk)
  unfold regret
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum per).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have : ∀ i ∈ Sstar, ∑ t ∈ Finset.Icc 1 T, (LCB I tb α K o (t + 1) i - LCB I tb α K o t i) =
      LCB I tb α K o (T + 1) i - LCB I tb α K o 1 i := fun i _ =>
    tele (fun t => LCB I tb α K o t i) T
  rw [Finset.sum_congr rfl this]
