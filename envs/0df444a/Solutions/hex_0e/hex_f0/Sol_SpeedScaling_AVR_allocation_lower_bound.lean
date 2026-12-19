-- Prove2me | solution 1 for SpeedScaling.AVR.allocation_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T15:12:12.189322+00:00
-- url     : https://prove2.me/submissions/ffa02123-6655-4729-a1b8-07892bc2a288

import Definitions.hex_06.hex_07.Def_SpeedScaling_AVR_Model

set_option autoImplicit false
open SpeedScaling.AVR MeasureTheory

private lemma intervalIntegrable_of_piecewise_const
    {M : ℕ} (σ : Fin (M + 1) → ℝ) (hσ : StrictMono σ) (f : ℝ → ℝ)
    (hf : ∀ k : Fin M, ∃ c : ℝ, ∀ t ∈ Set.Ioo (σ k.castSucc) (σ k.succ), f t = c) :
    IntervalIntegrable f volume (σ 0) (σ (Fin.last M)) := by
  have hstep : ∀ k : Fin M, IntervalIntegrable f volume (σ k.castSucc) (σ k.succ) := by
    intro k
    obtain ⟨c, hc⟩ := hf k
    have hle : σ k.castSucc ≤ σ k.succ := (hσ (Fin.castSucc_lt_succ)).le
    have hcongr : (fun _ => c) =ᵐ[volume.restrict (Set.uIoc (σ k.castSucc) (σ k.succ))] f := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      have hne : ∀ᵐ t ∂volume, t ≠ σ k.succ := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le hle] at hmem
      exact (hc t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩).symm
    exact (intervalIntegrable_const (c := c)).congr_ae hcongr
  have hind : ∀ r : ℕ, (hr : r ≤ M) → IntervalIntegrable f volume (σ 0) (σ ⟨r, Nat.lt_succ_of_le hr⟩) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact IntervalIntegrable.refl
    | succ r ih =>
      intro hr
      have hr' : r < M := hr
      have hprev := ih (Nat.le_of_lt hr')
      have hcur := hstep ⟨r, hr'⟩
      exact hprev.trans hcur
  simpa [Fin.last] using hind M le_rfl

private lemma sum_integral_subpartition
    {m : ℕ} (τ : Fin (m + 1) → ℝ) (f : ℝ → ℝ) (ia ib : Fin (m + 1)) (h : ia ≤ ib)
    (hint : ∀ i : Fin m, IntervalIntegrable f volume (τ i.castSucc) (τ i.succ)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => ia.val ≤ i.val ∧ i.val < ib.val),
      ∫ t in τ i.castSucc..τ i.succ, f t) = ∫ t in τ ia..τ ib, f t := by
  have hcard : ∀ d : ℕ, ∀ (a b : Fin (m + 1)), b.val = a.val + d →
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < b.val),
        ∫ t in τ i.castSucc..τ i.succ, f t) = ∫ t in τ a..τ b, f t := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have hba : a = b := Fin.ext (by omega)
      subst hba
      have hempty : Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < a.val) = ∅ := by
        ext i; simp
      rw [hempty, Finset.sum_empty, intervalIntegral.integral_same]
    | succ d ih =>
      intro a b hab
      have hlt : a.val + d < m := by omega
      let c : Fin (m + 1) := ⟨a.val + d, by omega⟩
      let ilast : Fin m := ⟨a.val + d, hlt⟩
      have hfilt : Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < b.val) =
          insert ilast (Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < c.val)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ilast, c]
        constructor
        · intro ⟨h1, h2⟩
          by_cases heq : i.val = a.val + d
          · left; exact Fin.ext heq
          · right; omega
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨by simp [ilast], by simp [ilast]; omega⟩
          · exact ⟨h1, by omega⟩
      have hnotmem : ilast ∉ Finset.univ.filter (fun i : Fin m => a.val ≤ i.val ∧ i.val < c.val) := by
        simp [ilast, c]
      rw [hfilt, Finset.sum_insert hnotmem, ih a c rfl]
      have hcs : ilast.castSucc = c := Fin.ext rfl
      have hsu : ilast.succ = b := Fin.ext (by dsimp [ilast]; omega)
      rw [add_comm]
      have hint_ac : IntervalIntegrable f volume (τ a) (τ c) := by
        clear hfilt hnotmem ih
        have htr : ∀ k : ℕ, (hk : a.val + k ≤ m) →
            IntervalIntegrable f volume (τ a) (τ ⟨a.val + k, Nat.lt_succ_of_le hk⟩) := by
          intro k
          induction k with
          | zero =>
            intro _; simpa using (IntervalIntegrable.refl (a := τ a) (f := f) (μ := volume))
          | succ k ihk =>
            intro hk
            have hk' : a.val + k < m := by omega
            exact (ihk (by omega)).trans (hint ⟨a.val + k, hk'⟩)
        exact htr d (by omega)
      have hint_cb : IntervalIntegrable f volume (τ c) (τ b) := by
        rw [← hcs, ← hsu]; exact hint ilast
      rw [hcs, hsu]
      exact intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cb
  exact hcard (ib.val - ia.val) ia ib (by omega)

theorem _root_.solution
    {n m : ℕ} (J : Instance n) (τ : Fin (m + 1) → ℝ) (hτ : StrictMono τ)
    (h0 : τ 0 = J.t0) (h1 : τ (Fin.last m) = J.t1)
    (hrefa : ∀ j, ∃ i, τ i = J.a j) (hrefb : ∀ j, ∃ i, τ i = J.b j)
    (S : Schedule n) (hS : IsSchedule J S) (hF : Feasible J S) :
    ∃ w : Fin n → Fin m → ℝ, (∀ j i, 0 ≤ w j i) ∧
      (∀ j i, ¬ (J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j) → w j i = 0) ∧
      (∀ j, ∑ i, w j i = J.R j) ∧
      ∑ i : Fin m, (∑ j, w j i) ^ 2 / (τ i.succ - τ i.castSucc) ≤ energy (fun x : ℝ => x ^ 2) J S := by
  rcases hS with ⟨hs_nonneg, M, σ, _, hσ, hσ0, hσ1, hσconst⟩
  have hint_s_full : IntervalIntegrable S.s volume J.t0 J.t1 := by
    rw [← hσ0, ← hσ1]
    exact intervalIntegrable_of_piecewise_const σ hσ S.s (fun k => (hσconst k).1)
  have hint_s2_full : IntervalIntegrable (fun t => S.s t ^ 2) volume J.t0 J.t1 := by
    rw [← hσ0, ← hσ1]
    refine intervalIntegrable_of_piecewise_const σ hσ (fun t => S.s t ^ 2) (fun k => ?_)
    obtain ⟨v, hv⟩ := (hσconst k).1
    exact ⟨v ^ 2, fun t ht => by rw [hv t ht]⟩
  have hint_ex_full : ∀ j : Fin n, IntervalIntegrable (execSpeed S j) volume J.t0 J.t1 := by
    intro j
    rw [← hσ0, ← hσ1]
    refine intervalIntegrable_of_piecewise_const σ hσ (execSpeed S j) (fun k => ?_)
    obtain ⟨v, hv⟩ := (hσconst k).1
    obtain ⟨q, hq⟩ := (hσconst k).2
    exact ⟨v * if q = some j then 1 else 0, fun t ht => by simp [execSpeed, hv t ht, hq t ht]⟩
  have hsub_int : ∀ (f : ℝ → ℝ) (i : Fin m),
      IntervalIntegrable f volume J.t0 J.t1 →
      IntervalIntegrable f volume (τ i.castSucc) (τ i.succ) := by
    intro f i hf
    have ha : J.t0 ≤ τ i.castSucc := by rw [← h0]; exact hτ.monotone (Fin.zero_le _)
    have hb : τ i.succ ≤ J.t1 := by rw [← h1]; exact hτ.monotone (Fin.le_last _)
    have hab : τ i.castSucc ≤ τ i.succ := (hτ (Fin.castSucc_lt_succ)).le
    have h01 : J.t0 ≤ J.t1 := J.ht.le
    exact hf.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le h01]; exact Set.Icc_subset_Icc ha hb)
  let w : Fin n → Fin m → ℝ := fun j i =>
    if J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j then
      ∫ t in τ i.castSucc..τ i.succ, execSpeed S j t
    else 0
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · -- 0 ≤ w j i
    intro j i
    dsimp [w]
    split_ifs with h
    · apply intervalIntegral.integral_nonneg (hτ (Fin.castSucc_lt_succ)).le
      intro t ht
      have htIcc : t ∈ Set.Icc J.t0 J.t1 := by
        exact ⟨le_trans (J.ha j) (le_trans h.1 ht.1), le_trans ht.2 (le_trans h.2 (J.hb j))⟩
      dsimp [execSpeed]
      apply mul_nonneg (hs_nonneg t htIcc)
      split_ifs <;> norm_num
    · exact le_rfl
  · -- w j i = 0 outside window
    intro j i hnot
    dsimp [w]
    rw [if_neg hnot]
  · -- ∑ i, w j i = J.R j
    intro j
    obtain ⟨ia, hia⟩ := hrefa j
    obtain ⟨ib, hib⟩ := hrefb j
    have hlt : ia < ib := hτ.lt_iff_lt.mp (by rw [hia, hib]; exact J.hab j)
    have hiff : ∀ i : Fin m, (J.a j ≤ τ i.castSucc ∧ τ i.succ ≤ J.b j) ↔ (ia.val ≤ i.val ∧ i.val < ib.val) := by
      intro i
      rw [← hia, ← hib, hτ.le_iff_le, hτ.le_iff_le]
      change (ia.val ≤ i.val ∧ i.val + 1 ≤ ib.val) ↔ (ia.val ≤ i.val ∧ i.val < ib.val)
      omega
    have hsum_eq : ∑ i : Fin m, w j i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => ia.val ≤ i.val ∧ i.val < ib.val),
          ∫ t in τ i.castSucc..τ i.succ, execSpeed S j t := by
      dsimp [w]
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp [hiff i]
    rw [hsum_eq, sum_integral_subpartition τ (execSpeed S j) ia ib hlt.le (fun i => hsub_int _ i (hint_ex_full j)),
      hia, hib]
    exact hF j
  · -- energy lower bound
    have henergy_eq : energy (fun x : ℝ => x ^ 2) J S =
        ∑ i : Fin m, ∫ t in τ i.castSucc..τ i.succ, S.s t ^ 2 := by
      unfold energy
      rw [← h0, ← h1]
      have := sum_integral_subpartition τ (fun t => S.s t ^ 2) 0 (Fin.last m) (Fin.zero_le _)
        (fun i => hsub_int _ i hint_s2_full)
      have hall : Finset.univ.filter (fun i : Fin m => (0 : Fin (m + 1)).val ≤ i.val ∧ i.val < (Fin.last m).val) =
          Finset.univ := by
        ext i; simp [Fin.last]
      rw [hall] at this
      exact this.symm
    rw [henergy_eq]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hlen_pos : 0 < τ i.succ - τ i.castSucc := sub_pos.mpr (hτ (Fin.castSucc_lt_succ))
    have hle_i : τ i.castSucc ≤ τ i.succ := (hτ (Fin.castSucc_lt_succ)).le
    have hw_le_int : ∑ j : Fin n, w j i ≤ ∫ t in τ i.castSucc..τ i.succ, S.s t := by
      have h1' : ∑ j : Fin n, w j i ≤ ∑ j : Fin n, ∫ t in τ i.castSucc..τ i.succ, execSpeed S j t := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        dsimp [w]
        split_ifs
        · exact le_rfl
        · apply intervalIntegral.integral_nonneg hle_i
          intro t ht
          have htIcc : t ∈ Set.Icc J.t0 J.t1 := by
            refine ⟨le_trans ?_ ht.1, le_trans ht.2 ?_⟩
            · rw [← h0]; exact hτ.monotone (Fin.zero_le _)
            · rw [← h1]; exact hτ.monotone (Fin.le_last _)
          dsimp [execSpeed]
          apply mul_nonneg (hs_nonneg t htIcc)
          split_ifs <;> norm_num
      have h2 : ∑ j : Fin n, ∫ t in τ i.castSucc..τ i.succ, execSpeed S j t =
          ∫ t in τ i.castSucc..τ i.succ, ∑ j : Fin n, execSpeed S j t := by
        rw [intervalIntegral.integral_finset_sum]
        intro j _
        exact hsub_int _ i (hint_ex_full j)
      have h3 : ∫ t in τ i.castSucc..τ i.succ, (∑ j : Fin n, execSpeed S j t) ≤
          ∫ t in τ i.castSucc..τ i.succ, S.s t := by
        apply intervalIntegral.integral_mono_on hle_i
        · have hfn : (fun u => ∑ j : Fin n, execSpeed S j u) = ∑ j : Fin n, execSpeed S j := by ext u; simp
          rw [hfn]; exact IntervalIntegrable.sum Finset.univ (fun j _ => hsub_int _ i (hint_ex_full j))
        · exact hsub_int _ i hint_s_full
        · intro t ht
          have htIcc : t ∈ Set.Icc J.t0 J.t1 := by
            refine ⟨le_trans ?_ ht.1, le_trans ht.2 ?_⟩
            · rw [← h0]; exact hτ.monotone (Fin.zero_le _)
            · rw [← h1]; exact hτ.monotone (Fin.le_last _)
          have hst : 0 ≤ S.s t := hs_nonneg t htIcc
          simp only [execSpeed, ← Finset.mul_sum]
          have hsum_le1 : ∑ j : Fin n, (if S.job t = some j then (1 : ℝ) else 0) ≤ 1 := by
            cases hq : S.job t with
            | none => simp
            | some j0 =>
              have : ∑ j : Fin n, (if some j0 = some j then (1 : ℝ) else 0) = 1 := by
                simp
              linarith
          nlinarith
      linarith
    have hw_nonneg : 0 ≤ ∑ j : Fin n, w j i := by
      apply Finset.sum_nonneg
      intro j _
      dsimp [w]
      split_ifs with h
      · apply intervalIntegral.integral_nonneg hle_i
        intro t ht
        have htIcc : t ∈ Set.Icc J.t0 J.t1 :=
          ⟨le_trans (J.ha j) (le_trans h.1 ht.1), le_trans ht.2 (le_trans h.2 (J.hb j))⟩
        dsimp [execSpeed]
        apply mul_nonneg (hs_nonneg t htIcc)
        split_ifs <;> norm_num
      · exact le_rfl
    -- Cauchy-Schwarz via 0 ≤ ∫ (S.s t - c)^2
    set I1 := ∫ t in τ i.castSucc..τ i.succ, S.s t
    set I2 := ∫ t in τ i.castSucc..τ i.succ, S.s t ^ 2
    set L := τ i.succ - τ i.castSucc
    set c := I1 / L
    have hcs_int : 0 ≤ ∫ t in τ i.castSucc..τ i.succ, (S.s t - c) ^ 2 := by
      apply intervalIntegral.integral_nonneg hle_i
      intro t _
      exact sq_nonneg _
    have hexpand : ∫ t in τ i.castSucc..τ i.succ, (S.s t - c) ^ 2 =
        I2 - 2 * c * I1 + c ^ 2 * L := by
      have hfn : (fun t => (S.s t - c) ^ 2) = fun t => S.s t ^ 2 - (2 * c) * S.s t + c ^ 2 := by
        ext t; ring
      rw [hfn]
      have hs1 := hsub_int _ i hint_s_full
      have hs2 := hsub_int _ i hint_s2_full
      rw [intervalIntegral.integral_add (hs2.sub (hs1.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hs2 (hs1.const_mul _),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
      simp [smul_eq_mul, L, I1, I2, mul_comm]
    have hcs : I1 ^ 2 / L ≤ I2 := by
      have hL_ne : L ≠ 0 := ne_of_gt hlen_pos
      have h0 : 0 ≤ I2 - I1 ^ 2 / L := by
        have : I2 - 2 * c * I1 + c ^ 2 * L = I2 - I1 ^ 2 / L := by
          dsimp [c]; field_simp; ring
        linarith
      linarith
    have hsq_le : (∑ j : Fin n, w j i) ^ 2 ≤ I1 ^ 2 := by nlinarith
    calc
      (∑ j : Fin n, w j i) ^ 2 / L ≤ I1 ^ 2 / L := div_le_div_of_nonneg_right hsq_le hlen_pos.le
      _ ≤ I2 := hcs
