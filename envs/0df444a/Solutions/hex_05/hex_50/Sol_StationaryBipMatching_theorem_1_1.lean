-- Prove2me | solution 1 for StationaryBipMatching.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:13:36.226591+00:00
-- url     : https://prove2.me/submissions/b60cf34c-caba-4832-a7bc-2b0fe97688a4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_be.hex_3a.Thm_StationaryBipMatching_claim_2_1
import Theorems.hex_06.hex_35.Thm_StationaryBipMatching_claim_2_2
import Theorems.hex_d4.hex_89.Thm_StationaryBipMatching_lemma_3_5
import Theorems.hex_a2.hex_53.Thm_StationaryBipMatching_proposition_3_7
import Theorems.hex_ce.hex_03.Thm_StationaryBipMatching_online_policy_selection

open StationaryBipMatching DynStochMatching.Reward Finset Filter

private lemma monoVWHC {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.offFeasible x)
    {a b c d : ℝ} (hac : a ≤ c) (hbd : b ≤ d) :
    M.IsVWHC x a b → M.IsVWHC x c d := by
  classical
  have hterm (i : Fin m) (j : Fin k) : 0 ≤ x.edge i j * M.reward i j :=
    mul_nonneg (hx.2.2.1 i j) (M.reward_nonneg i j)
  have hg (S : Finset (Fin k)) : 0 ≤ M.lpGainSet x S := by
    apply sum_nonneg
    intro j _
    apply sum_nonneg
    intro i _
    exact mul_nonneg (M.reward_nonneg i j) (hx.2.2.1 i j)
  have hard : M.hardSet x a b ⊆ M.hardSet x c d := by
    intro j hj
    simp only [Market.hardSet,mem_filter,mem_univ,true_and] at hj ⊢
    obtain ⟨r,hr,hband,hprob⟩ := hj
    have hu : r*(1+a) ≤ r*(1+c) := by gcongr
    refine ⟨r,hr,?_,?_⟩
    · apply le_trans (b := (1-a) * M.lpGainSet x {j})
      · exact mul_le_mul_of_nonneg_right (by linarith) (hg _)
      apply hband.trans
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_univ _,h₁,h₂.trans hu⟩
      · exact fun i _ _ => hterm i j
    · apply le_trans (b := 1-2*b) (by linarith)
      apply hprob.trans
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨_,hl,hu',hp⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_univ _,hl,hu'.trans hu,by linarith⟩
      · exact fun i _ _ => div_nonneg (hx.2.2.1 i j) (M.onRate_pos j).le
  intro h
  apply lt_of_le_of_lt (b := M.lpGainSet x (univ \ M.hardSet x a b))
  · apply sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_sdiff.mpr ⟨mem_univ _,fun h => (Finset.mem_sdiff.mp hj).2 (hard h)⟩)
    intro j _ _
    exact sum_nonneg fun i _ => mul_nonneg (M.reward_nonneg i j) (hx.2.2.1 i j)
  exact h.trans_le (mul_le_mul_of_nonneg_right hac (hg _))

open MeasureTheory
open scoped ENNReal
private lemma optOn_nonneg {m k : ℕ} (M : Market m k) : 0 ≤ M.optOn := by
  let π : MatchingPolicy := fun _ _ => ⊤
  have had : admissible M.toInstance π := by
    refine ⟨fun _ => measurable_const,fun e t ht => ⟨∅,@MeasurableSet.empty _ (observableSpace M.toInstance t),?_⟩,?_⟩
    · simp [π]
    · simp [π,feasiblePath]
  have hz : averageReward M.toInstance π = 0 := by
    simp [averageReward,expectedReward,accumulatedRewardPart,π]
  rw [← hz]
  exact le_iSup (fun p : {p : MatchingPolicy // admissible M.toInstance p} => averageReward M.toInstance p.val) ⟨π,had⟩

theorem solution : ∃ δ : ℝ, 0 < δ ∧ ∃ P : Program, IsPolyTimeMatching P (fun _ _ => 0) ∧
    ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k),
      admissible M.toInstance (programPolicy O P [] M) ∧
      M.gain (programPolicy O P [] M) ≥ ((1 - 1 / Real.exp 1 + δ : ℝ) : EReal) * M.optOn := by
  obtain ⟨b,hb,easy⟩ := lemma_3_5
  obtain ⟨ζ,hζ,bal⟩ := proposition_3_7
  obtain ⟨f,hf,hfpos,hf0,bal⟩ := bal id ⟨continuousOn_id,strictMono_id.strictMonoOn _,rfl⟩
  let base := 1-1/Real.exp 1
  have hbase : 0 ≤ base := sub_nonneg.mpr ((div_le_one (Real.exp_pos _)).mpr (by simp))
  have close : ∀ᶠ e : ℝ in nhds 0, base+ζ/2 < (1-f e)*(base+ζ) := by
    have hc : Continuous (fun e => (1-f e)*(base+ζ)) := by fun_prop
    apply hc.continuousAt.eventually_const_lt
    change base+ζ/2 < (1-f 0)*(base+ζ)
    rw [hf0]; linarith
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp close
  obtain ⟨q,hq,hqsmall⟩ := exists_rat_btwn (lt_min hr (by norm_num : (0:ℝ)<1/10))
  have hq' : (q:ℝ)<1/10 := lt_of_lt_of_le hqsmall (min_le_right ..)
  have bound := hball (show dist (q:ℝ) 0 < r by rw [Real.dist_eq,sub_zero,abs_of_pos hq]; exact lt_of_lt_of_le hqsmall (min_le_left ..))
  obtain ⟨B,hB,bal⟩ := bal q (2*q) hq hq' (by positivity) rfl
  obtain ⟨r',hr',near⟩ := (Metric.continuousWithinAt_iff.mp (hb.1.1 0 (by simp))) (2*q) (by positivity)
  let u := min r' (2*(q:ℝ)) / 2
  have hu : 0 < u := by dsimp [u]; positivity
  have hur : u < r' := by dsimp [u]; linarith [min_le_left r' (2*(q:ℝ))]
  have huq : u ≤ 2*q := by dsimp [u]; linarith [min_le_right r' (2*(q:ℝ))]
  have hbu : 0 < b u := by
    rw [← hb.1.2.2]
    exact hb.1.2.1 (by simp) (by exact hu.le) hu
  have hnear := near (show u ∈ Set.Ici 0 from hu.le) (show dist u 0 < r' by simpa [Real.dist_eq, abs_of_pos hu] using hur)
  rw [hb.1.2.2, Real.dist_eq,sub_zero,abs_of_pos hbu] at hnear
  let e := b u / 2
  have he : 0 < e := by dsimp [e]; positivity
  have heq : e ≤ q := by dsimp [e]; linarith
  obtain ⟨c,hc,easy⟩ := easy e u he (heq.trans_lt hq') hu (by dsimp [e]; ring)
  obtain ⟨solver,C,d,hs⟩ := claim_2_2
  obtain ⟨P,hP,switcher⟩ := online_policy_selection q (by exact_mod_cast hq)
    (by exact (Rat.cast_lt (K := ℝ)).mp (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hq' : (q:ℝ) < ((1/10 : ℚ):ℝ))) B hB solver C d hs
  let δ := min c (ζ/2)
  have hδ : 0 < δ := lt_min hc (by positivity)
  have hn : 0 ≤ base+δ := by linarith
  refine ⟨δ,hδ,P,hP,?_⟩
  intro O m k M
  obtain ⟨x,hx,hardBranch,easyBranch⟩ := switcher O m k M
  have gainNN : 0 ≤ M.lpGain x := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (M.reward_nonneg i j) (hx.1.1.2.2.1 i j)
  have optBound : M.optOn ≤ (M.lpGain x : EReal) := by
    apply (claim_2_1 M).trans
    apply iSup_le
    intro y
    exact EReal.coe_le_coe_iff.mpr (hx.2 y.val y.property)
  by_cases hv : M.IsVWHC x q (2*q)
  · rw [hardBranch hv]
    obtain ⟨hadm,hgain⟩ := bal O m k M x hx hv
    refine ⟨hadm,?_⟩
    apply le_trans _ hgain
    apply mul_le_mul_of_nonneg_right _ (optOn_nonneg M)
    apply EReal.coe_le_coe_iff.mpr
    exact (add_le_add_right (min_le_right c (ζ/2)) base).trans bound.le
  · obtain ⟨hadm,eqGain⟩ := easyBranch hv
    refine ⟨hadm,?_⟩
    rw [eqGain]
    have h := easy m k M x hx (le_of_not_gt (fun h => hv (monoVWHC M x hx.1.1 heq huq h)))
    have hsum : M.lpGainSet x univ = M.lpGain x := Finset.sum_comm
    rw [hsum] at h
    apply le_trans (mul_le_mul_of_nonneg_left optBound (EReal.coe_nonneg.mpr hn))
    apply le_trans _ h
    rw [← EReal.coe_mul,EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left c (ζ/2)) _) gainNN
