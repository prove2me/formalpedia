-- Prove2me | solution 1 for MmsApsXos.theorem_B_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:42:32.52349+00:00
-- url     : https://prove2.me/submissions/c837a621-4b90-4c56-beec-52b70be446a9

import Definitions.hex_38.hex_3f.Def_MmsApsXos_Algorithm3
open MmsApsXos Finset
private lemma xloss {m : ℕ} {v : Finset (Fin m) → ℝ} (hv : DSICHardRev.IsXOS v)
    (T B : Finset (Fin m)) : v T - v (T \ B) ≤ v (B ∩ T) := by
  obtain ⟨W,hW,_,he⟩ := hv
  obtain ⟨w,hw,hw'⟩ := exists_mem_eq_sup' hW (fun w => ∑ j ∈ T, w j)
  rw [he,hw',he,he]
  have hi := le_sup' (fun u => ∑ j ∈ B ∩ T, u j) hw
  have hd := le_sup' (fun u => ∑ j ∈ T \ B, u j) hw
  have hu : T \ B ∪ B ∩ T = T := by ext; simp; tauto
  have hs := sum_union (f:=w) (show Disjoint (T \ B) (B ∩ T) by rw [disjoint_left]; simp; tauto)
  rw [hu] at hs
  linarith

private lemma filter_bound {m : ℕ} {v : Finset (Fin m) → ℝ} (hv : DSICHardRev.IsXOS v)
    (w : Finset (Fin m) → ℝ) (hw : ∀ S, 0 ≤ w S) (B : Finset (Fin m)) (F : Finset (Fin m) → Finset (Fin m))
    (c : ℝ) (hc : 0≤c) (ord : List (Finset (Fin m))) (ho : ord.Nodup) :
    remVal v w F - c ≤ remVal v w (filtering v w B F c ord) := by
  classical
  let f := fun S => w S * v (B ∩ F S)
  let cost := fun t => ((ord.take t).map f).sum
  let k := Nat.findGreatest (fun t => cost t ≤ c) ord.length
  have hcost : cost k ≤ c := Nat.findGreatest_spec (P:=fun t => cost t ≤ c) (Nat.zero_le _) (by simpa [cost] using hc)
  have hsum : ∑ S, (if S ∈ ord.take k then f S else 0) = cost k := by
    rw [← sum_filter]
    simp only [← List.mem_toFinset,filter_mem_eq_inter,univ_inter]
    exact List.sum_toFinset f ho.take
  have hl : remVal v w F - remVal v w (filtering v w B F c ord) ≤ cost k := by
    unfold remVal
    rw [← sum_sub_distrib,← hsum]
    apply sum_le_sum
    intro S _
    change w S * v (F S) - w S * v (if S ∈ ord.take k then F S \ B else F S) ≤ _
    by_cases hS : S ∈ ord.take k
    · simp only [if_pos hS]
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (xloss hv _ _) (hw _)
    · simp [hS]
  linarith

private lemma ini {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ)
    (hnorm : ∀ i, IsNormalAPSPartition univ (v i) (1/(n:ℝ)) (lam i))
    (i : Fin n) : (alg3Init v lam (n+1)).beta v lam i = 1 := by
  have hd (B : Finset (Fin m)) (j : Fin n) : damage v lam B j ≤ 1 := by
    unfold damage
    rw [← (hnorm j).1.1.2.2.1]
    apply sum_le_sum
    intro S _
    have hw := (hnorm j).1.1.1 S
    rcases hw.eq_or_lt with h|h
    · simp [← h]
    · obtain ⟨hu,w,hw',hadd⟩ := (hnorm j).2.2.1 S h
      have hs := hadd S le_rfl
      rw [hadd _ inter_subset_right]
      have hle := sum_le_sum_of_subset_of_nonneg (inter_subset_right : B ∩ S ⊆ S) (fun j _ _ => hw' j)
      exact mul_le_of_le_one_right hw (hle.trans_eq (hs.symm.trans hu))
  have hD (B : Finset (Fin m)) : ¬ (n:ℝ)+1 < damageExcept v lam univ i B := by
    unfold damageExcept
    have hl := sum_le_sum (s:=univ.erase i) (fun j _ => hd B j)
    have hh : ((univ.erase i).card:ℝ) ≤ n := by
      exact_mod_cast (show (univ.erase i).card ≤ n by simpa using card_le_card (erase_subset (a:=i) (s:=univ)))
    simp only [sum_const,nsmul_eq_mul,mul_one] at hl
    linarith
  simp only [AState.beta,remVal,alg3Init,if_neg (hD _)]
  rw [← (hnorm i).1.1.2.2.1]
  apply sum_congr rfl
  intro S _
  rcases ((hnorm i).1.1.1 S).eq_or_lt with h|h
  · simp [← h]
  · simp [((hnorm i).2.2.1 S h).1]

private lemma all_time {S : Type} (step : S → PMF S) (init : S) (p : ℕ → S → Prop) (h : p 0 init)
    (hs : ∀ k s, p k s → ∀ t ∈ (step s).support, p (k+1) t)
    (k : ℕ) (ω : Fin (k+1) → S) (hω : ω ∈ (engineTraj step init k).support) :
    ∀ j, p (j:Fin (k+1)).val (ω j) := by
  induction k with
  | zero =>
    simp [engineTraj] at hω
    subst ω
    intro j
    have hj : j.val = 0 := by omega
    simpa [hj] using h
  | succ k ih =>
    obtain ⟨η,hη,hl⟩ := (PMF.mem_support_bind_iff _ _ _).mp hω
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hl
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hs _ _ (ih η hη (Fin.last k)) _ ht
    · simpa using ih η hη i

theorem solution (αs : ℝ)
    (hαs : (12 * αs - 3) * Real.log (3 * αs) / (1 - 3 * αs) = 3 * Real.log 3 / 2 - 2)
    (α : ℝ) (hα : 1 / 4 < α) (hααs : α < αs) :
    ∃ nα : ℕ, ∀ n : ℕ, nα ≤ n → ∃ c D : ℝ, 0 < c ∧ 0 < D ∧
      ∀ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ), (∀ i, DSICHardRev.IsXOS (v i)) →
      ∀ lam : Fin n → Finset (Fin m) → ℝ,
        (∀ i, IsNormalAPSPartition Finset.univ (v i) (1 / (n : ℝ)) (lam i)) →
        (∀ i, SmallItems Finset.univ (v i) α) →
        ∀ ch : AChoices n m, ch.Valid v lam α →
          ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤
            (alg3Law v lam α c D ch).toOuterMeasure
              {ω | ∀ k : Fin (n + 1), ∀ i ∈ (ω k).active,
                α + (αs - α) / 2 ≤ (ω k).beta v lam i} := by
  have hs1 : αs < 1 := by
    by_contra! h
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<3) (by linarith : 3≤3*αs)
    have hne : 1-3*αs ≠ 0 := by linarith
    have he := (div_eq_iff hne).mp hαs
    have hlog := Real.log_three_gt_d9
    nlinarith [mul_nonneg (show 0≤12*αs-3 by linarith) (sub_nonneg.mpr hl),
      mul_nonneg (show 0≤αs-1 by linarith) (show 0≤Real.log 3-1 by linarith)]
  let t := α+(αs-α)/2
  have ht : t<1 := by dsimp [t]; linarith
  refine ⟨1,fun n hn => ?_⟩
  let c := (1-t)/(n:ℝ)
  have hc : 0<c := by positivity [c,sub_pos.mpr ht]
  refine ⟨c,n+1,hc,by positivity,?_⟩
  intro m v hv lam hnorm hsmall ch hch
  have hstep (s : AState n m) (s' : AState n m) (hs' : s' ∈ (engineStep v lam α c ∅ ch s).support)
      (i : Fin n) : s.beta v lam i - c ≤ s'.beta v lam i := by
    unfold engineStep at hs'
    split at hs'
    next =>
      obtain ⟨B,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
      simp only [AState.beta,engineUpdate,notMem_empty,if_false]
      split
      · exact filter_bound (hv i) _ (hnorm i).1.1.1 _ _ c hc.le _ (hch.2.2 s i B).1
      · linarith
    next =>
      simp at hs'
      subst s'
      linarith
  have hsup : (alg3Law v lam α c (n+1) ch).support ⊆
      {ω | ∀ k : Fin (n+1), ∀ i ∈ (ω k).active, t ≤ (ω k).beta v lam i} := by
    intro ω hω k i _
    have hbase : ∀ i, 1 - (0:ℕ)*c ≤ (alg3Init v lam (n+1)).beta v lam i := by
      intro i
      simp [ini v lam hnorm]
    have hb := all_time _ (alg3Init v lam (n+1)) (fun k s => ∀ i, 1-(k:ℝ)*c ≤ s.beta v lam i)
      hbase (fun k s hs s' h' i => by push_cast; linarith [hstep s s' h' i,hs i]) n ω hω k i
    have hk : (k.val:ℝ) ≤ n := by exact_mod_cast (show k.val≤n by omega)
    have hn' : (n:ℝ)*c = 1-t := by dsimp [c]; field_simp
    linarith [mul_le_mul_of_nonneg_right hk hc.le]
  rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr hsup]
  exact (ENNReal.ofReal_le_ofReal (show 1-1/(n:ℝ) ≤ 1 by linarith [one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)])).trans_eq (by simp)
