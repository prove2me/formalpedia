-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_01
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T23:06:34.956302+00:00
-- url     : https://prove2.me/submissions/0f7d89e1-6a96-4295-86c3-e8c2685469a2

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

import Theorems.hex_d1.hex_c5.Thm_AdaptiveRefresh_Main_RAMImplementation_OnlinePlacement_iterate_of_running

import Theorems.hex_a7.hex_a7.Thm_AdaptiveRefresh_Main_RAMImplementation_halfLinkKernel_correct

import Theorems.hex_3c.hex_aa.Thm_AdaptiveRefresh_Main_RAMImplementation_insertDegLinkCode_correct

import Theorems.hex_2d.hex_57.Thm_AdaptiveRefresh_Main_RAMImplementation_insertLoadCode_correct

import Theorems.hex_46.hex_d8.Thm_AdaptiveRefresh_Main_RAMImplementation_insertWriteOutCode_correct

import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate

import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetReplay
end AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

section

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem pow_le_one_of_unit (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    q ^ i ≤ 1 := pow_le_one₀ hq.1 hq.2

private theorem pow_le_pow_of_index (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {i j : ℕ} (hij : i ≤ j) : q ^ j ≤ q ^ i := by
  rw [show j = i + (j - i) by omega, pow_add]
  simpa using mul_le_mul_of_nonneg_left (pow_le_one_of_unit q hq (j-i)) (pow_nonneg hq.1 i)

private theorem geometricGap_eq_iff (q u : ℝ) (length j : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (hj : j < length) :
    geometricGap q u length = j ↔ u ∈ Set.Ico (q ^ (j + 1)) (q ^ j) := by
  classical
  constructor
  · intro he
    unfold geometricGap at he
    split at he
    · rename_i h
      have hlower := (Nat.find_spec h).2
      rw [he] at hlower
      refine ⟨hlower, ?_⟩
      cases j with
      | zero => simpa using hu.2
      | succ j =>
        by_contra hge
        have hprev : j < length ∧ q ^ (j + 1) ≤ u := ⟨by omega, le_of_not_gt hge⟩
        have hmin := Nat.find_min' h hprev
        omega
    · omega
  · intro hu'
    have h : ∃ i, i < length ∧ q ^ (i + 1) ≤ u := ⟨j, hj, hu'.1⟩
    unfold geometricGap
    rw [dif_pos h]
    apply Nat.le_antisymm (Nat.find_min' h ⟨hj, hu'.1⟩)
    by_contra hlt
    have hpow := pow_le_pow_of_index q hq (show Nat.find h + 1 ≤ j by omega)
    exact (not_le_of_gt hu'.2) (hpow.trans (Nat.find_spec h).2)

private theorem geometricGap_all_fail_iff (q u : ℝ) (length : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u < 1) :
    geometricGap q u length = length ↔ u < q ^ length := by
  classical
  constructor
  · intro he
    by_contra hn
    cases length with
    | zero =>
      exact hn (by simpa using hu)
    | succ length =>
      have hh : ∃ j, j < length + 1 ∧ q ^ (j + 1) ≤ u :=
        ⟨length, Nat.lt_succ_self _, le_of_not_gt hn⟩
      unfold geometricGap at he
      rw [dif_pos hh] at he
      have hlt := (Nat.find_spec hh).1
      omega
  · intro hu
    have hn : ¬ ∃ j, j < length ∧ q ^ (j + 1) ≤ u := by
      rintro ⟨j, hj, hju⟩
      exact (not_le_of_gt hu) ((pow_le_pow_of_index q hq (show j+1 ≤ length by omega)).trans hju)
    unfold geometricGap
    rw [dif_neg hn]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private structure RankUpdateState (s : ArithmeticState) (base node : ℕ) (δ : ℝ) : Prop where
  pc : s.pc = 1
  base_reg : s.nr 70 = base
  node_reg : s.nr 71 = node
  zero_reg : s.nr 72 = 0
  delta_reg : s.rr 70 = δ
  running : s.halted = false

private theorem rank_update_step (s : ArithmeticState) (base node : ℕ) (δ : ℝ)
    (hs : RankUpdateState s base node δ) :
    let parent := s.nm (base + node)
    let a := (arithmeticStep rankUpdateKernel)^[6] s
    a.pc = (if parent ≤ 0 then 7 else 1) ∧ a.halted = false ∧
      a.nr 70 = base ∧ a.nr 71 = parent ∧ a.nr 72 = 0 ∧ a.rr 70 = δ ∧
      a.nm = s.nm ∧
      a.rm = Function.update s.rm (base+node) (s.rm (base+node)+δ) := by
  simp [Function.iterate_succ_apply', arithmeticStep, rankUpdateKernel, hs.pc, hs.running,
    hs.base_reg, hs.node_reg, hs.delta_reg, hs.zero_reg]

private theorem rank_update_path (s : ArithmeticState) (base node : ℕ) (δ : ℝ)
    (path : List ℕ) (hne : path ≠ []) (hs : RankUpdateState s base node δ)
    (hchain : RankParentChain s.nm base node path) :
    let a := (arithmeticStep rankUpdateKernel)^[6 * path.length] s
    a.pc = 7 ∧ a.halted = false ∧ a.nm = s.nm ∧ a.rm = addAlongRankPath s.rm base δ path := by
  induction path generalizing s node with
  | nil => exact (hne rfl).elim
  | cons x rest ih =>
    obtain ⟨rfl, hx, hc⟩ := hchain
    let a := (arithmeticStep rankUpdateKernel)^[6] s
    let parent := s.nm (base + node)
    obtain ⟨hpc, hh, hb, hp, hz, hd, hm, hw⟩ := rank_update_step s base node δ hs
    change a.pc = (if parent ≤ 0 then 7 else 1) at hpc
    cases rest with
    | nil =>
      have hzero : parent = 0 := hc
      refine ⟨?_, hh, hm, hw⟩
      change a.pc = 7
      rw [hzero] at hpc
      simpa only [le_refl, if_pos] using hpc
    | cons y rest =>
      have hp0 : 0 < parent := by
        obtain ⟨he, hy, _⟩ := hc
        change parent = y at he
        rwa [he]
      have ha : RankUpdateState a base parent δ :=
        ⟨by simpa only [if_neg hp0.not_ge] using hpc, hb, hp, hz, hd, hh⟩
      have hc' : RankParentChain a.nm base parent (y :: rest) := by rwa [hm]
      have hstep := ih a parent (by simp) ha hc'
      rw [show 6 * (node :: y :: rest).length = 6 * (y :: rest).length + 6 by
        simp; omega, Function.iterate_add_apply]
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.1.trans hm, by
        rw [addAlongRankPath, ← hw]
        exact hstep.2.2.2⟩

private theorem rankUpdateKernel_correct (s : ArithmeticState) (base node : ℕ) (δ : ℝ)
    (path : List ℕ) (hne : path ≠ [])
    (hpc : s.pc = 0) (hh : s.halted = false)
    (hb : s.nr 70 = base) (hn : s.nr 71 = node) (hd : s.rr 70 = δ)
    (hchain : RankParentChain s.nm base node path) :
    let a := (arithmeticStep rankUpdateKernel)^[6 * path.length + 1] s
    a.pc = 7 ∧ a.halted = false ∧ a.nm = s.nm ∧ a.rm = addAlongRankPath s.rm base δ path := by
  have hinit : arithmeticStep rankUpdateKernel s =
      {s with pc := 1, nr := Function.update s.nr 72 0} := by
    simp [arithmeticStep, rankUpdateKernel, hpc, hh]
  rw [Function.iterate_add_apply, Function.iterate_one, hinit]
  let a := {s with pc := 1, nr := Function.update s.nr 72 0}
  have ha : RankUpdateState a base node δ :=
    ⟨rfl, by simpa [a] using hb, by simpa [a] using hn, by simp [a], hd, hh⟩
  exact rank_update_path a base node δ path hne ha hchain

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Deterministic edge samples at successive analytical tape indices. -/
private noncomputable def sampledBatch (p : ℝ) (ω : ℕ → ℝ) (k : ℕ) (edges : Graph) : Graph := by
  classical
  exact ((edges.zipIdx k).filter (fun e => ω e.2 < p)).map
    (fun e => {e.1 with weight := p⁻¹})

/-- Observables needed when matching actual sampling steps to a fixed transcript. -/
private structure RefreshBoundary {n : ℕ} (initial final : RefreshState n) (sampled : Graph) : Prop where
  stopped : final.stopped = false
  pending : final.pending = []
  live : final.live = initial.live
  sparsifier : final.H = initial.H ++ sampled
  refreshes : final.refreshes = initial.refreshes
  counterRepairs : final.counterRepairs = initial.counterRepairs
  deletions : final.deletions = initial.deletions

end AdaptiveRefresh.Main.RAMImplementation

end

section

open MeasureTheory

open scoped BigOperators ENNReal

namespace AdaptiveRefresh.Main.RAMImplementation

private def gapWindow (q : ℝ) (spec : ℕ × ℕ) : Set ℝ :=
  if spec.2 < spec.1 then Set.Ico (q ^ (spec.2 + 1)) (q ^ spec.2)
  else Set.Ico 0 (q ^ spec.2)

/-- On a uniform draw the gap result is the specified digit exactly on its
half-open interval. -/
private theorem gapWindow_iff (q u : ℝ) (s : ℕ × ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1) (hs : s.2 ≤ s.1) :
    u ∈ gapWindow q s ↔ geometricGap q u s.1 = s.2 := by
  unfold gapWindow
  rcases hs.lt_or_eq with hlt | heq
  · rw [if_pos hlt]
    exact (geometricGap_eq_iff q u _ _ hq hu hlt).symm
  · rw [if_neg (by omega), heq]
    exact ⟨fun h => (geometricGap_all_fail_iff q u _ hq hu.2).mpr h.2,
      fun h => ⟨hu.1, (geometricGap_all_fail_iff q u _ hq hu.2).mp h⟩⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem onlineStep_drawCount_mono (P : OnlineProgram) (n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    s.history.2.2.length ≤ (onlineStep P n m b T η G dec S ω s).history.2.2.length := by
  unfold onlineStep
  dsimp only
  split
  · exact le_rfl
  · split <;> first | exact le_rfl | simp only [List.length_append,List.length_singleton]; omega | skip
    split
    · exact le_rfl
    · split <;> exact le_rfl

private theorem onlineStep_tape_congr (P : OnlineProgram) (n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω τ : ℕ → ℝ) (s : InteractionState)
    (h : ∀ i < (onlineStep P n m b T η G dec S ω s).history.2.2.length, τ i = ω i) :
    onlineStep P n m b T η G dec S τ s = onlineStep P n m b T η G dec S ω s := by
  unfold onlineStep at h ⊢
  dsimp only at h ⊢
  split <;> rename_i active
  · rfl
  · split <;> try rfl
    rename_i d fetched
    simp only [if_neg active,fetched,List.length_append,List.length_singleton] at h
    rw [h s.history.2.2.length (by omega)]

private theorem interaction_tape_agree (P : OnlineProgram) (n m b T : ℕ) (η : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (k : ℕ) (ω τ : ℕ → ℝ)
    (h : ∀ i < (interaction P n m b T η G dec S ω k).history.2.2.length, τ i = ω i) :
    interaction P n m b T η G dec S τ k = interaction P n m b T η G dec S ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let v := interaction P n m b T η G dec S ω k
    let step := onlineStep P n m b T η G dec S
    unfold interaction at h
    rw [Function.iterate_succ_apply'] at h
    change ∀ i < (step ω v).history.2.2.length, τ i = ω i at h
    have he := ih (fun i hi => h i (hi.trans_le (onlineStep_drawCount_mono P n m b T η G dec S ω v)))
    change (onlineStep P n m b T η G dec S τ)^[k+1] _ = (step ω)^[k+1] _
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change step τ (interaction P n m b T η G dec S τ k) = step ω v
    rw [he]
    exact onlineStep_tape_congr P n m b T η G dec S ω τ v h

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Child subtrees occupy adjacent, disjoint ranges of leaf addresses. -/
private theorem activeTreeLeaves_range (alive : ℕ → Bool) (depth node k : ℕ)
    (hk : k ∈ activeTreeLeaves alive depth node) :
    2^depth * node ≤ k ∧ k < 2^depth * (node+1) := by
  induction depth generalizing node with
  | zero =>
    unfold activeTreeLeaves at hk
    split at hk <;> simp_all
  | succ depth ih =>
    rw [activeTreeLeaves, List.mem_append] at hk
    rw [pow_succ]
    have heq : 2^depth*2*(node+1) = 2^depth*(2*node+1+1) := by ring
    have hlo : 2^depth*2*node = 2^depth*(2*node) := by ring
    rw [heq,hlo]
    rcases hk with hl | hr
    · obtain ⟨ha,hb⟩ := ih _ hl
      exact ⟨ha,hb.trans_le (Nat.mul_le_mul_left _ (by omega))⟩
    · obtain ⟨ha,hb⟩ := ih _ hr
      exact ⟨(Nat.mul_le_mul_left _ (by omega)).trans ha,hb⟩

private theorem activeTreeLeaves_nodup (alive : ℕ → Bool) (depth node : ℕ) :
    (activeTreeLeaves alive depth node).Nodup := by
  induction depth generalizing node with
  | zero => unfold activeTreeLeaves; split <;> simp
  | succ depth ih =>
    rw [activeTreeLeaves,List.nodup_append]
    refine ⟨ih _,ih _,?_⟩
    intro k hl j hr he
    subst j
    exact (not_lt_of_ge (activeTreeLeaves_range alive depth _ k hr).1)
      (activeTreeLeaves_range alive depth _ k hl).2

private theorem activeTreeLeaves_remove (alive : ℕ → Bool) (depth node leaf : ℕ) :
    activeTreeLeaves (Function.update alive leaf false) depth node =
      (activeTreeLeaves alive depth node).filter (fun k => k ≠ leaf) := by
  induction depth generalizing node with
  | zero =>
    by_cases he : node = leaf
    · subst node
      simp [activeTreeLeaves]
    · cases hAlive : alive node <;> simp [activeTreeLeaves,he,hAlive]
  | succ depth ih =>
    simp only [activeTreeLeaves,List.filter_append,ih]

private theorem addAlongRankPath_at (mem : ℕ → ℝ) (base : ℕ) (δ : ℝ) (path : List ℕ)
    (hd : path.Nodup) (node : ℕ) :
    addAlongRankPath mem base δ path (base+node) =
      mem (base+node) + if node ∈ path then δ else 0 := by
  classical
  induction path generalizing mem with
  | nil => simp [addAlongRankPath]
  | cons x xs ih =>
    have hds := List.nodup_cons.mp hd
    simp only [addAlongRankPath]
    rw [ih _ hds.2]
    by_cases he : node = x
    · subst node
      simp [hds.1]
    · have hidx : base+node ≠ base+x := by omega
      simp [he,hidx]

private theorem activeTreeLeaves_remove_count (alive : ℕ → Bool) (depth node leaf : ℕ) :
    ((activeTreeLeaves (Function.update alive leaf false) depth node).length : ℝ) =
      ((activeTreeLeaves alive depth node).length : ℝ) -
        if leaf ∈ activeTreeLeaves alive depth node then 1 else 0 := by
  classical
  let L := activeTreeLeaves alive depth node
  have hl := List.length_eq_length_filter_add (l := L) (fun k => decide (k ≠ leaf))
  have hcount : (L.filter (fun k => !decide (k ≠ leaf))).length = L.count leaf := by
    rw [List.count_eq_length_filter]
    congr 2
    funext k
    by_cases h : k = leaf <;> simp [h]
  rw [hcount] at hl
  rw [activeTreeLeaves_remove]
  change ((L.filter (fun k => k ≠ leaf)).length : ℝ) =
    (L.length : ℝ) - if leaf ∈ L then 1 else 0
  have hc := activeTreeLeaves_nodup alive depth node
  by_cases hm : leaf ∈ L
  · have he : L.count leaf = 1 := by rw [List.Nodup.count hc, if_pos hm]
    rw [if_pos hm]
    rw [he] at hl
    have hreal : (L.length : ℝ) = ((L.filter (fun k => k ≠ leaf)).length : ℝ) + 1 := by
      exact_mod_cast hl
    linarith
  · rw [if_neg hm,sub_zero]
    have he := List.count_eq_zero_of_not_mem hm
    rw [he,Nat.add_zero] at hl
    exact_mod_cast hl.symm

private theorem rankTree_counts_after_removal (mem : ℕ → ℝ) (alive : ℕ → Bool)
    (base leaf depth node : ℕ) (path : List ℕ)
    (hd : path.Nodup) (hs : ValidActiveTree mem base alive depth node)
    (hp : MarksActiveAncestors alive leaf path depth node) :
    ValidActiveTree (addAlongRankPath mem base (-1) path) base
      (Function.update alive leaf false) depth node := by
  classical
  have hroot (d v : ℕ) (hc : mem (base+v) = (activeTreeLeaves alive d v).length)
      (hmark : v ∈ path ↔ leaf ∈ activeTreeLeaves alive d v) :
      addAlongRankPath mem base (-1) path (base+v) =
        (activeTreeLeaves (Function.update alive leaf false) d v).length := by
    rw [addAlongRankPath_at mem base (-1) path hd v, hc,
      activeTreeLeaves_remove_count]
    by_cases ht : v ∈ path
    · simp [ht, hmark.mp ht, sub_eq_add_neg]
    · have hnot : leaf ∉ activeTreeLeaves alive d v := fun h => ht (hmark.mpr h)
      simp [ht,hnot]
  induction depth generalizing node with
  | zero => exact hroot 0 node hs hp
  | succ d ih =>
    exact ⟨hroot _ _ hs.1 hp.1, ih _ hs.2.1 hp.2.1, ih _ hs.2.2 hp.2.2⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- A complete heap path visits at most one node at each depth. -/
private theorem counter_path_depth (parents : ℕ → ℕ) (links node : ℕ) (path : List ℕ)
    (hchain : RankParentChain parents links node path)
    (hheap : ∀ v ∈ path, parents (links+v) = v / 2) :
    path.length ≤ node.log2+1 := by
  induction path generalizing node with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨rfl,hpositive,htail⟩ := hchain
    rw [hheap node List.mem_cons_self] at htail
    cases rest with
    | nil => simp
    | cons y rest =>
      have hp : 0 < node / 2 := by
        obtain ⟨he,hy,_⟩ := htail
        omega
      have hb := ih _ htail (fun v hv => hheap v (List.mem_cons_of_mem _ hv))
      have hshift : node >>> 1 = node / 2 := by simp [Nat.shiftRight_eq_div_pow]
      have hlog := Nat.log2_eq_succ_log2_shiftRight (n := node) (by rw [hshift]; omega)
      rw [hshift] at hlog
      simp only [List.length_cons] at hb ⊢
      omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem rankUpdate_preserves (s : ArithmeticState) (k r : ℕ)
    (hr : r ≠ 71 ∧ r ≠ 72 ∧ r ≠ 73) :
    ((arithmeticStep rankUpdateKernel)^[k] s).nr r = s.nr r ∧
    ((arithmeticStep rankUpdateKernel)^[k] s).rr 70 = s.rr 70 := by
  induction k generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hn,hw⟩ := ih (arithmeticStep rankUpdateKernel s)
    rw [hn,hw]
    by_cases hh : s.halted = true
    · simp [arithmeticStep,hh]
    · by_cases hp : s.pc < 7
      · generalize he : s.pc = j at hp
        interval_cases j <;> simp [arithmeticStep,rankUpdateKernel,hh,he,hr.1,hr.2.1,hr.2.2]
      · have he : rankUpdateKernel[s.pc]? = none :=
          List.getElem?_eq_none (show rankUpdateKernel.length ≤ s.pc by change 7 ≤ s.pc; omega)
        simp [arithmeticStep,hh,he]

private theorem deleteEndpointPaths_correct (s : ArithmeticState) (u v lu lv : ℕ)
    (pu pv : List ℕ) (hu : pu ≠ []) (hv : pv ≠ [])
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h70 : s.nr 70 = u) (h71 : s.nr 71 = lu)
    (h74 : s.nr 74 = v) (h75 : s.nr 75 = lv) (hd : s.rr 70 = -1)
    (hU : RankParentChain s.nm u lu pu) (hV : RankParentChain s.nm v lv pv) :
    let z := (arithmeticStep deleteEndpointPaths)^[6*(pu.length+pv.length)+4] s
    z.pc = 16 ∧ z.halted = false ∧ z.nm = s.nm ∧
      z.rm = addAlongRankPath (addAlongRankPath s.rm u (-1) pu) v (-1) pv := by
  let i := 6*pu.length+1
  let j := 6*pv.length+1
  let a := (arithmeticStep rankUpdateKernel)^[i] s
  obtain ⟨hp1,hh1,hn1,hr1⟩ := rankUpdateKernel_correct s u lu (-1) pu hu hpc hh h70 h71 hd hU
  change a.pc = 7 at hp1
  change a.halted = false at hh1
  have hfirst : (arithmeticStep deleteEndpointPaths)^[i] s = a := by
    have h := placed_arith_iterate [] rankUpdateKernel
      ([.natAdd 70 74 0,.natAdd 71 75 0] ++ rankUpdateKernel.map (relocateArithmetic 9)) i s hh1
    simpa [placedArithBlock,deleteEndpointPaths,rankUpdateKernel,relocateArithmetic,
      arithmeticAt,List.append_assoc,a] using h
  let t := {a with pc := 0, nr := Function.update (Function.update a.nr 70 v) 71 lv}
  have ha0 := (rankUpdate_preserves s i 0 (by decide)).1.trans h0
  have ha74 := (rankUpdate_preserves s i 74 (by decide)).1.trans h74
  have ha75 := (rankUpdate_preserves s i 75 (by decide)).1.trans h75
  change a.nr 0 = 0 at ha0
  change a.nr 74 = v at ha74
  change a.nr 75 = lv at ha75
  have hmid : (arithmeticStep deleteEndpointPaths)^[2] a = arithmeticAt 9 t := by
    simp [Function.iterate_succ_apply',deleteEndpointPaths,rankUpdateKernel,arithmeticStep,
      arithmeticAt,t,hh1,hp1,ha0,ha74,ha75]
  have htV : RankParentChain t.nm v lv pv := by change RankParentChain a.nm v lv pv; rwa [hn1]
  obtain ⟨hp2,hh2,hn2,hr2⟩ := rankUpdateKernel_correct t v lv (-1) pv hv rfl hh1
    (by simp [t]) (by simp [t]) ((rankUpdate_preserves s i 0 (by decide)).2.trans hd) htV
  let before := rankUpdateKernel ++ [.natAdd 70 74 0,.natAdd 71 75 0]
  have hlen : before.length = 9 := rfl
  have hend := placed_arith_iterate before rankUpdateKernel [] j t hh2
  change (arithmeticStep deleteEndpointPaths)^[j] (arithmeticAt 9 t) = _ at hend
  dsimp only
  rw [show 6*(pu.length+pv.length)+4 = j+(2+i) by dsimp [i,j]; omega,
    Function.iterate_add_apply,Function.iterate_add_apply _ 2 i,hfirst,hmid,hend]
  exact ⟨congrArg (9+·) hp2,hh2,hn2.trans hn1,by change _ = _; rw [show t.rm = addAlongRankPath s.rm u (-1) pu from hr1] at hr2; exact hr2⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem sampledGraph_readOutput {b : SampledBases} {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ}
    {w : ℕ → ℝ} {s : ArithmeticState} (hinv : SampledGraphInv b G H halves w s.nm s.rm) :
    readOutput s = H.map fun idx =>
      let e := G.getD idx ⟨0, 0, 0, 0⟩
      ⟨e.id, e.u, e.v, w idx⟩ := by
  unfold readOutput
  refine List.ext_getElem ?_ ?_
  · simp [hinv.len_eq]
  · intro k hk1 hk2
    simp only [List.length_map, List.length_range, hinv.len_eq] at hk1
    have ho := hinv.out_edge k hk1
    have hmem : H[k] < G.length := hinv.memG _ (List.getElem_mem hk1)
    have hgd : G.getD H[k] ⟨0, 0, 0, 0⟩ = G[H[k]] := by
      simp [List.getD_eq_getElem?_getD, hmem]
    simp only [List.getElem_map, List.getElem_range, hgd]
    rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2]

private theorem sampledGraph_half_bound {b : SampledBases} {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ}
    {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ} (hinv : SampledGraphInv b G H halves w nm rm)
    {u x : ℕ} (hu : u < b.n) (hx : x ∈ halves u) :
    0 < x ∧ x < 2 * b.m + 1 := by
  obtain ⟨idx, _, hi, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := (hinv.half_spec u hu x).mp hx <;>
    have := hinv.gm <;> omega

private theorem sampledGraph_halves_disjoint {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm)
    {u1 u2 x : ℕ} (hu1 : u1 < b.n) (hu2 : u2 < b.n) (hne : u1 ≠ u2)
    (hx1 : x ∈ halves u1) (hx2 : x ∈ halves u2) : False := by
  obtain ⟨i, _, hi, ⟨rfl, hiu⟩ | ⟨rfl, hiv⟩⟩ := (hinv.half_spec u1 hu1 x).mp hx1
  · obtain ⟨j, _, hj, ⟨heq, hju⟩ | ⟨heq, _⟩⟩ := (hinv.half_spec u2 hu2 _).mp hx2
    · have : i = j := by omega
      subst this; exact hne (hiu.symm.trans hju)
    · omega
  · obtain ⟨j, _, hj, ⟨heq, _⟩ | ⟨heq, hjv⟩⟩ := (hinv.half_spec u2 hu2 _).mp hx2
    · omega
    · have : i = j := by omega
      subst this; exact hne (hiv.symm.trans hjv)

private theorem relocateArithmetic_zero (i : ArithmeticInstruction) : relocateArithmetic 0 i = i := by
  cases i <;> (try rfl)
  all_goals simp [relocateArithmetic]

private theorem map_relocateArithmetic_zero (c : List ArithmeticInstruction) :
    c.map (relocateArithmetic 0) = c := by
  induction c with
  | nil => rfl
  | cons x xs ih => simp [relocateArithmetic_zero, ih]

private theorem arithmeticAt_zero (s : ArithmeticState) : arithmeticAt 0 s = s := by
  cases s; simp [arithmeticAt]

private theorem arithmeticAt_pc_zero {st : ArithmeticState} {off : ℕ} (h : st.pc = off) :
    arithmeticAt off {st with pc := 0} = st := by
  cases st; simp [arithmeticAt] at h ⊢; omega

private theorem arithmeticAt_add_pc_zero {st : ArithmeticState} {a b : ℕ} (h : st.pc = b) :
    arithmeticAt (a + b) {st with pc := 0} = arithmeticAt a st := by
  cases st; simp [arithmeticAt] at h ⊢; omega

private def instrNoRealReg (i : ArithmeticInstruction) : Bool :=
  match i with
  | .realConst .. | .realAdd .. | .realSub .. | .realMul .. | .realDiv .. | .realLoad .. => false
  | _ => true

private theorem iterate_rr_of_noRealReg (code : List ArithmeticInstruction)
    (hno : ∀ i ∈ code, instrNoRealReg i = true) (k : ℕ) (s : ArithmeticState) :
    ((arithmeticStep code)^[k] s).rr = s.rr := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    cases hh : s.halted with
    | true => simp [arithmeticStep, hh]
    | false =>
      cases hget : code[s.pc]? with
      | none => simp [arithmeticStep, hh, hget]
      | some instr =>
        have hi := hno instr (List.mem_of_getElem? hget)
        cases instr <;> simp [instrNoRealReg] at hi <;> simp [arithmeticStep, hh, hget]
        all_goals split <;> rfl

private def instrDstLt100 (i : ArithmeticInstruction) : Bool :=
  match i with
  | .natConst d _ | .natAdd d _ _ | .natSub d _ _ | .natLoad d _ => decide (d < 100)
  | _ => true

private theorem iterate_nr_ge100_of (code : List ArithmeticInstruction)
    (hno : ∀ i ∈ code, instrDstLt100 i = true) (k : ℕ) (s : ArithmeticState) :
    ∀ r, 100 ≤ r → ((arithmeticStep code)^[k] s).nr r = s.nr r := by
  induction k generalizing s with
  | zero => intro r _; rfl
  | succ k ih =>
    intro r hr
    rw [Function.iterate_succ_apply, ih _ r hr]
    cases hh : s.halted with
    | true => simp [arithmeticStep, hh]
    | false =>
      cases hget : code[s.pc]? with
      | none => simp [arithmeticStep, hh, hget]
      | some instr =>
        have hi := hno instr (List.mem_of_getElem? hget)
        cases instr <;> simp [instrDstLt100] at hi <;> simp [arithmeticStep, hh, hget]
        all_goals (try rw [Function.update_of_ne (by omega)])
        all_goals (try (split <;> rfl))

private theorem insertMidCode_correct (s : ArithmeticState) (v headHBase prevH : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h23 : s.nr 23 = v) (h24 : s.nr 24 = 1) (h25 : s.nr 25 = headHBase) (h93 : s.nr 93 = prevH) :
    ∃ s1, (arithmeticStep insertMidCode)^[2] s = s1 ∧
      s1.pc = 2 ∧ s1.halted = false ∧ s1.nm = s.nm ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 90, s1.nr r = s.nr r) ∧
      s1.nr 90 = headHBase + v ∧ s1.nr 91 = s.nr 91 ∧ s1.nr 92 = s.nr 92 ∧
      s1.nr 93 = prevH + 1 := by
  refine ⟨_, rfl, ?_⟩
  have hrun : (arithmeticStep insertMidCode)^[2] s =
      {s with
        pc := 2
        nr := Function.update (Function.update s.nr 90 (headHBase + v)) 93 (prevH + 1)} := by
    simp [Function.iterate_succ_apply', arithmeticStep, insertMidCode, hpc, hh, h23, h24, h25, h93]
  rw [hrun]
  refine ⟨rfl, hh, rfl, rfl, rfl, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, (show r ≠ 90 by omega), (show r ≠ 93 by omega)]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]

set_option maxHeartbeats 2000000 in
private theorem sampledInsertKernel_correct (b : SampledBases) (hdisj : DisjointSampledBases b)
    (G : Graph) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ)
    (s : ArithmeticState) (idx : ℕ) (wNew : ℝ)
    (hinv : SampledGraphInv b G H halves w s.nm s.rm)
    (hb : SampledBaseRegs b s.nr)
    (hidx : idx < G.length) (hnot : idx ∉ H)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h20 : s.nr 20 = idx) (hrr20 : s.rr 20 = wNew) :
    ∃ steps ≤ 65,
      let a := (arithmeticStep sampledInsertKernel)^[steps] s
      let e := G[idx]
      let halves' := Function.update (Function.update halves e.u ((2 * idx + 1) :: halves e.u))
        e.v ((2 * idx + 2) :: halves e.v)
      a.pc = 65 ∧ a.halted = false ∧
      (∀ r < 20, a.nr r = s.nr r) ∧
      (∀ r, 40 ≤ r → r < 90 → a.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → a.nr r = s.nr r) ∧
      a.rr = s.rr ∧
      (∀ addr, b.edgeIdBase ≤ addr → a.nm addr = s.nm addr) ∧
      (∀ addr, b.m ≤ addr → a.rm addr = s.rm addr) ∧
      SampledGraphInv b G (H ++ [idx]) halves' (Function.update w idx wNew) a.nm a.rm := by
  let e := G[idx]
  have he_mem : e ∈ G := List.getElem_mem hidx
  have heValid := hinv.validG.2 e he_mem
  have hu_bnd : e.u < b.n := heValid.1
  have hv_bnd : e.v < b.n := heValid.2.1
  have huv : e.u ≠ e.v := heValid.2.2.1
  have hgm : G.length ≤ b.m := hinv.gm
  have htab := hinv.edge_tables idx hidx
  have hH_lt : H.length < G.length := by
    have hnd : (idx :: H).Nodup := List.nodup_cons.mpr ⟨hnot, hinv.nodupH⟩
    have hsub : (idx :: H).toFinset ⊆ Finset.range G.length := by
      intro x hx
      rw [List.mem_toFinset, List.mem_cons] at hx
      rw [Finset.mem_range]
      rcases hx with rfl | hx
      · exact hidx
      · exact hinv.memG x hx
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hc
    simpa using hc
  have hk_m : H.length < b.m := lt_of_lt_of_le hH_lt hgm
  have hidx_m : idx < b.m := lt_of_lt_of_le hidx hgm
  have hd_SlotIdx := hdisj.hSlotIdx
  have hd_hSlot1 := hdisj.hhSlot1
  have hd_degH := hdisj.hdegH
  have hd_headH := hdisj.hheadH
  have hd_nextH := hdisj.hnextH
  have hd_prevH := hdisj.hprevH
  have hd_edgeId := hdisj.hedgeId
  have hd_edgeU := hdisj.hedgeU
  have hd_edgeV := hdisj.hedgeV
  have hd_halfIdx := hdisj.hhalfIdx
  -- Stage 1: insertLoadCode (11 steps)
  have hb1 : sampledInsertKernel = placedArithBlock [] insertLoadCode
      (insertWriteOutCode.map (relocateArithmetic 11) ++
       insertDegLinkCode.map (relocateArithmetic 28) ++
       halfLinkKernel.map (relocateArithmetic 43) ++
       insertMidCode.map (relocateArithmetic 53) ++
       halfLinkKernel.map (relocateArithmetic 55)) := by
    simp [sampledInsertKernel, placedArithBlock, map_relocateArithmetic_zero, List.append_assoc]
  obtain ⟨s1, hs1, hpc1, hh1, hnm1, hrm1, hrr1, hr20_1, hr40_1, h20_1, h21_1, h22_1, h23_1, h24_1, h27_1⟩ :=
    insertLoadCode_correct b s idx e.id e.u e.v hpc hh h0 h20 hb.hedgeId hb.hedgeU hb.hedgeV
      htab.1 htab.2.1 htab.2.2.1
  have hrun1 : (arithmeticStep sampledInsertKernel)^[11] s = s1 := by
    have hl0 : ([] : List ArithmeticInstruction).length = 0 := rfl
    rw [hb1, ← arithmeticAt_zero s, ← hl0,
      placed_arith_iterate [] insertLoadCode _ 11 s (hs1 ▸ hh1), hl0, arithmeticAt_zero, hs1]
  -- Stage 2: insertWriteOutCode (17 steps)
  let s1' : ArithmeticState := {s1 with pc := 0}
  have hb2 : sampledInsertKernel = placedArithBlock insertLoadCode insertWriteOutCode
      (insertDegLinkCode.map (relocateArithmetic 28) ++
       halfLinkKernel.map (relocateArithmetic 43) ++
       insertMidCode.map (relocateArithmetic 53) ++
       halfLinkKernel.map (relocateArithmetic 55)) := by
    simp [sampledInsertKernel, placedArithBlock, insertLoadCode, List.append_assoc]
  have hs1'_0 : s1'.nr 0 = 0 := (hr20_1 0 (by omega)).trans h0
  have hs1'_101 : s1'.nr 101 = b.slotIdxBase := (hr40_1 101 (by omega)).trans hb.hSlotIdx
  have hs1'_102 : s1'.nr 102 = b.hSlot1Base := (hr40_1 102 (by omega)).trans hb.hhSlot1
  have hs1'_21 : s1'.nr 21 = H.length := h21_1.trans hinv.len_eq
  have hs1'_rr : s1'.rr 20 = wNew := (congrFun hrr1 20).trans hrr20
  obtain ⟨s2, hs2, hpc2, hh2, hrr2, hr20_2, hr40_2, h20_2, h22_2, h23_2, h24_2, hrm2, hnm2⟩ :=
    insertWriteOutCode_correct b s1' idx H.length e.id e.u e.v wNew rfl hh1 hs1'_0
      hs1'_101 hs1'_102 h20_1 hs1'_21 h22_1 h23_1 h24_1 h27_1 hs1'_rr
  have hrun2 : (arithmeticStep sampledInsertKernel)^[17] s1 = arithmeticAt 11 s2 := by
    have hlen : insertLoadCode.length = 11 := rfl
    rw [hb2, ← arithmeticAt_pc_zero hpc1, ← hlen,
      placed_arith_iterate insertLoadCode insertWriteOutCode _ 17 s1' (hs2 ▸ hh2),
      hlen, hs2]
  -- Stage 3: insertDegLinkCode (15 steps)
  let s2' : ArithmeticState := {s2 with pc := 0}
  have hs2'_0 : s2'.nr 0 = 0 := (hr20_2 0 (by omega)).trans hs1'_0
  have hs2'_103 : s2'.nr 103 = b.degHBase :=
    (hr40_2 103 (by omega)).trans ((hr40_1 103 (by omega)).trans hb.hdegH)
  have hs2'_104 : s2'.nr 104 = b.headHBase :=
    (hr40_2 104 (by omega)).trans ((hr40_1 104 (by omega)).trans hb.hheadH)
  have hs2'_105 : s2'.nr 105 = b.nextHBase :=
    (hr40_2 105 (by omega)).trans ((hr40_1 105 (by omega)).trans hb.hnextH)
  have hs2'_106 : s2'.nr 106 = b.prevHBase :=
    (hr40_2 106 (by omega)).trans ((hr40_1 106 (by omega)).trans hb.hprevH)
  have hs2'_hdU : s2'.nm (b.degHBase + e.u) = (halves e.u).length := by
    rw [show s2'.nm (b.degHBase + e.u) = s2.nm (b.degHBase + e.u) from rfl, hnm2,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      show s1'.nm _ = s1.nm _ from rfl, hnm1]
    exact hinv.deg_eq e.u hu_bnd
  have hs2'_hdV : s2'.nm (b.degHBase + e.v) = (halves e.v).length := by
    rw [show s2'.nm (b.degHBase + e.v) = s2.nm (b.degHBase + e.v) from rfl, hnm2,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      show s1'.nm _ = s1.nm _ from rfl, hnm1]
    exact hinv.deg_eq e.v hv_bnd
  have hb3 : sampledInsertKernel = placedArithBlock
      (insertLoadCode ++ insertWriteOutCode.map (relocateArithmetic 11))
      insertDegLinkCode
      (halfLinkKernel.map (relocateArithmetic 43) ++
       insertMidCode.map (relocateArithmetic 53) ++
       halfLinkKernel.map (relocateArithmetic 55)) := by
    simp [sampledInsertKernel, placedArithBlock, insertLoadCode, insertWriteOutCode,
      List.append_assoc]
  obtain ⟨s3, hs3, hpc3, hh3, hrm3, hrr3, hr20_3, hr40_3, hr100_3, h0_3, h20_3, h23_3, h24_3, h25_3,
      h90_3, h91_3, h92_3, h93_3, hnm3⟩ :=
    insertDegLinkCode_correct b s2' idx e.u e.v (halves e.u).length (halves e.v).length
      rfl hh2 huv hs2'_0 hs2'_103 hs2'_104 hs2'_105 hs2'_106 h20_2 h22_2 h23_2 h24_2 hs2'_hdU hs2'_hdV
  have hrun3 : (arithmeticStep sampledInsertKernel)^[15] (arithmeticAt 11 s2) =
      arithmeticAt 28 s3 := by
    have hlen : (insertLoadCode ++ insertWriteOutCode.map (relocateArithmetic 11)).length = 11 + 17 := by
      simp [insertLoadCode, insertWriteOutCode]
    rw [hb3, ← arithmeticAt_add_pc_zero hpc2, ← hlen,
      placed_arith_iterate _ insertDegLinkCode _ 15 s2' (hs3 ▸ hh3), hlen, hs3]
  -- Stage 4: halfLinkKernel at (e.u, 2*idx + 1)
  let s3' : ArithmeticState := {s3 with pc := 0}
  have hdisjHN_u : ∀ x < 2 * b.m + 1, b.headHBase + e.u ≠ b.nextHBase + x := fun x _ => by omega
  have hdisjHP_u : ∀ x < 2 * b.m + 1, b.headHBase + e.u ≠ b.prevHBase + x := fun x _ => by omega
  have hdisjNP : ∀ x < 2 * b.m + 1, ∀ y < 2 * b.m + 1, b.nextHBase + x ≠ b.prevHBase + y :=
    fun x _ y _ => by omega
  have hnew_u : 2 * idx + 1 ∉ halves e.u := by
    intro hm
    obtain ⟨j, hj, _, ⟨hj1, _⟩ | ⟨hj2, _⟩⟩ := (hinv.half_spec e.u hu_bnd (2 * idx + 1)).mp hm
    · have : j = idx := by omega
      exact hnot (this ▸ hj)
    · omega
  have helb_u : ∀ x ∈ halves e.u, x < 2 * b.m + 1 := fun x hx =>
    (sampledGraph_half_bound hinv hu_bnd hx).2
  have hs3'_half_u : HalfListInv s3'.nm (b.headHBase + e.u) b.nextHBase b.prevHBase (halves e.u) := by
    have heq_nm : ∀ addr, (addr = b.headHBase + e.u ∨
        (∃ x < 2 * b.m + 1, addr = b.nextHBase + x) ∨
        (∃ x < 2 * b.m + 1, addr = b.prevHBase + x)) → s3'.nm addr = s.nm addr := by
      intro addr ha
      rw [show s3'.nm addr = s3.nm addr from rfl, hnm3, Function.update_of_ne (by rcases ha with rfl | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> omega),
        Function.update_of_ne (by rcases ha with rfl | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> omega),
        hnm2, Function.update_of_ne (by rcases ha with rfl | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> omega),
        Function.update_of_ne (by rcases ha with rfl | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> omega),
        Function.update_of_ne (by rcases ha with rfl | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> omega),
        Function.update_of_ne (by rcases ha with rfl | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> omega),
        Function.update_of_ne (by rcases ha with rfl | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> omega),
        Function.update_of_ne (by rcases ha with rfl | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> omega), hnm1]
    have hi := hinv.half_inv e.u hu_bnd
    refine ⟨hi.nodup, hi.pos, ?_, ?_, ?_⟩
    · rw [heq_nm _ (Or.inl rfl), hi.head_eq]
    · intro x hx
      rw [heq_nm _ (Or.inr (Or.inl ⟨x, helb_u x hx, rfl⟩)), hi.next_eq x hx]
    · intro x hx
      rw [heq_nm _ (Or.inr (Or.inr ⟨x, helb_u x hx, rfl⟩)), hi.prev_eq x hx]
  obtain ⟨k4, hk4, hpc4, hh4, hrm4, hr90_4, hrKeep4, hhalf4, hframe4⟩ :=
    halfLinkKernel_correct s3' (b.headHBase + e.u) b.nextHBase b.prevHBase (2 * idx + 1)
      (2 * b.m + 1) (halves e.u) rfl hh3 h0_3 h90_3 h91_3 h92_3 h93_3 (by omega) (by omega)
      hnew_u helb_u hs3'_half_u hdisjHN_u hdisjHP_u hdisjNP
  set s4 := (arithmeticStep halfLinkKernel)^[k4] s3'
  change s4.pc = 10 at hpc4
  change s4.halted = false at hh4
  change s4.rm = s3'.rm at hrm4
  change ∀ r < 90, s4.nr r = s3'.nr r at hr90_4
  change ∀ r ∈ ([90, 91, 92, 93] : List ℕ), s4.nr r = s3'.nr r at hrKeep4
  change HalfListInv s4.nm (b.headHBase + e.u) b.nextHBase b.prevHBase ((2 * idx + 1) :: halves e.u) at hhalf4
  change ∀ addr, addr ≠ b.headHBase + e.u → addr ≠ b.nextHBase + (2 * idx + 1) →
    addr ≠ b.prevHBase + (2 * idx + 1) → addr ≠ b.prevHBase + (halves e.u).headD 0 →
    s4.nm addr = s3'.nm addr at hframe4
  have hb4 : sampledInsertKernel = placedArithBlock
      (insertLoadCode ++ insertWriteOutCode.map (relocateArithmetic 11) ++
        insertDegLinkCode.map (relocateArithmetic 28))
      halfLinkKernel
      (insertMidCode.map (relocateArithmetic 53) ++
       halfLinkKernel.map (relocateArithmetic 55)) := by
    simp [sampledInsertKernel, placedArithBlock, insertLoadCode, insertWriteOutCode,
      insertDegLinkCode, List.append_assoc]
  have hr100_4 : ∀ r, 100 ≤ r → s4.nr r = s3'.nr r :=
    iterate_nr_ge100_of halfLinkKernel (by decide) k4 s3'
  have hrun4 : (arithmeticStep sampledInsertKernel)^[k4] (arithmeticAt 28 s3) =
      arithmeticAt 43 s4 := by
    have hlen : (insertLoadCode ++ insertWriteOutCode.map (relocateArithmetic 11) ++
        insertDegLinkCode.map (relocateArithmetic 28)).length = 28 + 15 := by
      simp [insertLoadCode, insertWriteOutCode, insertDegLinkCode]
    rw [hb4, ← arithmeticAt_add_pc_zero hpc3, ← hlen,
      placed_arith_iterate _ halfLinkKernel _ k4 s3' hh4, hlen]
  -- Stage 5: insertMidCode (2 steps)
  let s4' : ArithmeticState := {s4 with pc := 0}
  have hs4_rr : s4.rr = s3'.rr :=
    iterate_rr_of_noRealReg halfLinkKernel (by decide) k4 s3'
  have hs4_23 : s4'.nr 23 = e.v := (hr90_4 23 (by omega)).trans h23_3
  have hs4_24 : s4'.nr 24 = 1 := (hr90_4 24 (by omega)).trans h24_3
  have hs4_25 : s4'.nr 25 = b.headHBase := (hr90_4 25 (by omega)).trans h25_3
  have hs4_91 : s4'.nr 91 = b.nextHBase :=
    (hrKeep4 91 (by decide)).trans h91_3
  have hs4_92 : s4'.nr 92 = b.prevHBase :=
    (hrKeep4 92 (by decide)).trans h92_3
  have hs4_93 : s4'.nr 93 = 2 * idx + 1 :=
    (hrKeep4 93 (by decide)).trans h93_3
  have hb5 : sampledInsertKernel = placedArithBlock
      (insertLoadCode ++ insertWriteOutCode.map (relocateArithmetic 11) ++
        insertDegLinkCode.map (relocateArithmetic 28) ++
        halfLinkKernel.map (relocateArithmetic 43))
      insertMidCode
      (halfLinkKernel.map (relocateArithmetic 55)) := by
    simp [sampledInsertKernel, placedArithBlock, insertLoadCode, insertWriteOutCode,
      insertDegLinkCode, halfLinkKernel, List.append_assoc]
  obtain ⟨s5, hs5, hpc5, hh5, hnm5, hrm5, hrr5, hr90_5, h90_5, h91_5, h92_5, h93_5⟩ :=
    insertMidCode_correct s4' e.v b.headHBase (2 * idx + 1) rfl hh4 hs4_23 hs4_24 hs4_25 hs4_93
  have hrun5 : (arithmeticStep sampledInsertKernel)^[2] (arithmeticAt 43 s4) =
      arithmeticAt 53 s5 := by
    have hlen : (insertLoadCode ++ insertWriteOutCode.map (relocateArithmetic 11) ++
        insertDegLinkCode.map (relocateArithmetic 28) ++
        halfLinkKernel.map (relocateArithmetic 43)).length = 43 + 10 := by
      simp [insertLoadCode, insertWriteOutCode, insertDegLinkCode, halfLinkKernel]
    rw [hb5, ← arithmeticAt_add_pc_zero hpc4, ← hlen,
      placed_arith_iterate _ insertMidCode _ 2 s4' (hs5 ▸ hh5), hlen, hs5]
  -- Stage 6: halfLinkKernel at (e.v, 2*idx + 2)
  let s5' : ArithmeticState := {s5 with pc := 0}
  have hs5_0 : s5'.nr 0 = 0 :=
    (hr90_5 0 (by omega)).trans ((hr90_4 0 (by omega)).trans h0_3)
  have hs5_91 : s5'.nr 91 = b.nextHBase := h91_5.trans hs4_91
  have hs5_92 : s5'.nr 92 = b.prevHBase := h92_5.trans hs4_92
  have hs5_93 : s5'.nr 93 = 2 * idx + 2 := by rw [show s5'.nr 93 = s5.nr 93 from rfl, h93_5]
  have hdisjHN_v : ∀ x < 2 * b.m + 1, b.headHBase + e.v ≠ b.nextHBase + x := fun x _ => by omega
  have hdisjHP_v : ∀ x < 2 * b.m + 1, b.headHBase + e.v ≠ b.prevHBase + x := fun x _ => by omega
  have hnew_v : 2 * idx + 2 ∉ halves e.v := by
    intro hm
    obtain ⟨j, hj, _, ⟨hj1, _⟩ | ⟨hj2, _⟩⟩ := (hinv.half_spec e.v hv_bnd (2 * idx + 2)).mp hm
    · omega
    · have : j = idx := by omega
      exact hnot (this ▸ hj)
  have helb_v : ∀ x ∈ halves e.v, x < 2 * b.m + 1 := fun x hx =>
    (sampledGraph_half_bound hinv hv_bnd hx).2
  have hhead_u_ne_v : ∀ x ∈ halves e.v, x ≠ (halves e.u).headD 0 := by
    intro x hx
    cases h_eu : halves e.u with
    | nil => exact (sampledGraph_half_bound hinv hv_bnd hx).1.ne'
    | cons y ys =>
      simp only [List.headD_cons]
      intro hc; subst hc
      exact sampledGraph_halves_disjoint hinv hv_bnd hu_bnd huv.symm hx (h_eu ▸ List.mem_cons_self)
  have hs5'_half_v : HalfListInv s5'.nm (b.headHBase + e.v) b.nextHBase b.prevHBase (halves e.v) := by
    have hs4_eq : ∀ addr, (addr = b.headHBase + e.v ∨
        (∃ x ∈ halves e.v, addr = b.nextHBase + x) ∨
        (∃ x ∈ halves e.v, addr = b.prevHBase + x)) → s5'.nm addr = s3'.nm addr := by
      intro addr ha
      rw [show s5'.nm addr = s5.nm addr from rfl, hnm5]
      refine hframe4 addr ?_ ?_ ?_ ?_
      · rcases ha with rfl | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> omega
      · rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, _, rfl⟩
        · omega
        · intro hc
          have heq : x = 2 * idx + 1 := by omega
          exact hnew_u (heq ▸ (by
            obtain ⟨j, hj, _, ⟨hj1, _⟩ | ⟨hj2, _⟩⟩ := (hinv.half_spec e.v hv_bnd x).mp hx
            · have : j = idx := by omega
              exact (hnot (this ▸ hj)).elim
            · omega))
        · omega
      · rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · omega
        · have := helb_v x hx; omega
        · intro hc
          have heq : x = 2 * idx + 1 := by omega
          obtain ⟨j, hj, _, ⟨hj1, _⟩ | ⟨hj2, _⟩⟩ := (hinv.half_spec e.v hv_bnd x).mp hx
          · have : j = idx := by omega
            exact hnot (this ▸ hj)
          · omega
      · rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · omega
        · have := helb_v x hx; omega
        · intro hc
          have heq : x = (halves e.u).headD 0 := by omega
          exact hhead_u_ne_v x hx heq
    have hs3_eq : ∀ addr, (addr = b.headHBase + e.v ∨
        (∃ x ∈ halves e.v, addr = b.nextHBase + x) ∨
        (∃ x ∈ halves e.v, addr = b.prevHBase + x)) → s3'.nm addr = s.nm addr := by
      intro addr ha
      have hxb : ∀ x ∈ halves e.v, x < 2 * b.m + 1 := helb_v
      have hbnd_addr : addr = b.headHBase + e.v ∨ ∃ x < 2 * b.m + 1,
          addr = b.nextHBase + x ∨ addr = b.prevHBase + x := by
        rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, hxb x hx, Or.inl rfl⟩
        · exact Or.inr ⟨x, hxb x hx, Or.inr rfl⟩
      rw [show s3'.nm addr = s3.nm addr from rfl, hnm3,
        Function.update_of_ne (by rcases hbnd_addr with rfl | ⟨x, _, rfl | rfl⟩ <;> omega),
        Function.update_of_ne (by rcases hbnd_addr with rfl | ⟨x, _, rfl | rfl⟩ <;> omega),
        hnm2,
        Function.update_of_ne (by rcases hbnd_addr with rfl | ⟨x, _, rfl | rfl⟩ <;> omega),
        Function.update_of_ne (by rcases hbnd_addr with rfl | ⟨x, _, rfl | rfl⟩ <;> omega),
        Function.update_of_ne (by rcases hbnd_addr with rfl | ⟨x, _, rfl | rfl⟩ <;> omega),
        Function.update_of_ne (by rcases hbnd_addr with rfl | ⟨x, _, rfl | rfl⟩ <;> omega),
        Function.update_of_ne (by rcases hbnd_addr with rfl | ⟨x, _, rfl | rfl⟩ <;> omega),
        Function.update_of_ne (by rcases hbnd_addr with rfl | ⟨x, _, rfl | rfl⟩ <;> omega),
        hnm1]
    have hi := hinv.half_inv e.v hv_bnd
    refine ⟨hi.nodup, hi.pos, ?_, ?_, ?_⟩
    · rw [hs4_eq _ (Or.inl rfl), hs3_eq _ (Or.inl rfl), hi.head_eq]
    · intro x hx
      rw [hs4_eq _ (Or.inr (Or.inl ⟨x, hx, rfl⟩)), hs3_eq _ (Or.inr (Or.inl ⟨x, hx, rfl⟩)), hi.next_eq x hx]
    · intro x hx
      rw [hs4_eq _ (Or.inr (Or.inr ⟨x, hx, rfl⟩)), hs3_eq _ (Or.inr (Or.inr ⟨x, hx, rfl⟩)), hi.prev_eq x hx]
  obtain ⟨k6, hk6, hpc6, hh6, hrm6, hr90_6, _, hhalf6, hframe6⟩ :=
    halfLinkKernel_correct s5' (b.headHBase + e.v) b.nextHBase b.prevHBase (2 * idx + 2)
      (2 * b.m + 1) (halves e.v) rfl hh5 hs5_0 h90_5 hs5_91 hs5_92 hs5_93 (by omega) (by omega)
      hnew_v helb_v hs5'_half_v hdisjHN_v hdisjHP_v hdisjNP
  set s6 := (arithmeticStep halfLinkKernel)^[k6] s5'
  change s6.pc = 10 at hpc6
  change s6.halted = false at hh6
  change s6.rm = s5'.rm at hrm6
  change ∀ r < 90, s6.nr r = s5'.nr r at hr90_6
  change HalfListInv s6.nm (b.headHBase + e.v) b.nextHBase b.prevHBase ((2 * idx + 2) :: halves e.v) at hhalf6
  change ∀ addr, addr ≠ b.headHBase + e.v → addr ≠ b.nextHBase + (2 * idx + 2) →
    addr ≠ b.prevHBase + (2 * idx + 2) → addr ≠ b.prevHBase + (halves e.v).headD 0 →
    s6.nm addr = s5'.nm addr at hframe6
  have hb6 : sampledInsertKernel = placedArithBlock
      (insertLoadCode ++ insertWriteOutCode.map (relocateArithmetic 11) ++
        insertDegLinkCode.map (relocateArithmetic 28) ++
        halfLinkKernel.map (relocateArithmetic 43) ++
        insertMidCode.map (relocateArithmetic 53))
      halfLinkKernel [] := by
    simp [sampledInsertKernel, placedArithBlock, insertLoadCode, insertWriteOutCode,
      insertDegLinkCode, halfLinkKernel, insertMidCode, List.append_assoc]
  have hr100_6 : ∀ r, 100 ≤ r → s6.nr r = s5'.nr r :=
    iterate_nr_ge100_of halfLinkKernel (by decide) k6 s5'
  have hrun6 : (arithmeticStep sampledInsertKernel)^[k6] (arithmeticAt 53 s5) =
      arithmeticAt 55 s6 := by
    have hlen : (insertLoadCode ++ insertWriteOutCode.map (relocateArithmetic 11) ++
        insertDegLinkCode.map (relocateArithmetic 28) ++
        halfLinkKernel.map (relocateArithmetic 43) ++
        insertMidCode.map (relocateArithmetic 53)).length = 53 + 2 := by
      simp [insertLoadCode, insertWriteOutCode, insertDegLinkCode, halfLinkKernel, insertMidCode]
    rw [hb6, ← arithmeticAt_add_pc_zero hpc5, ← hlen,
      placed_arith_iterate _ halfLinkKernel [] k6 s5' hh6, hlen]
  -- Combine all 6 stages
  refine ⟨k6 + (2 + (k4 + (15 + (17 + 11)))), by omega, ?_⟩
  have hcomp : (arithmeticStep sampledInsertKernel)^[k6 + (2 + (k4 + (15 + (17 + 11))))] s =
      arithmeticAt 55 s6 := by
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_add_apply,
      hrun1, hrun2, hrun3, hrun4, hrun5, hrun6]
  rw [hcomp]
  dsimp only
  have hrr6 : s6.rr = s5'.rr :=
    iterate_rr_of_noRealReg halfLinkKernel (by decide) k6 s5'
  have hrm_final : s6.rm = Function.update s.rm H.length wNew := by
    rw [hrm6, hrm5, hrm4, hrm3, hrm2, hrm1]
  have hrr_final : s6.rr = s.rr :=
    hrr6.trans (hrr5.trans (hs4_rr.trans (hrr3.trans (hrr2.trans hrr1))))
  -- Helper: frame outside sampledWriteOut + degH(u,v) + halfLink(u) + halfLink(v)
  have hs6_eq_s2 : ∀ addr,
      addr ≠ b.degHBase + e.u → addr ≠ b.degHBase + e.v →
      addr ≠ b.headHBase + e.u → addr ≠ b.headHBase + e.v →
      addr ≠ b.nextHBase + (2 * idx + 1) → addr ≠ b.nextHBase + (2 * idx + 2) →
      addr ≠ b.prevHBase + (2 * idx + 1) → addr ≠ b.prevHBase + (2 * idx + 2) →
      addr ≠ b.prevHBase + (halves e.u).headD 0 → addr ≠ b.prevHBase + (halves e.v).headD 0 →
      s6.nm addr = s2.nm addr := by
    intro addr a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    rw [hframe6 addr a4 a6 a8 a10, hnm5, hframe4 addr a3 a5 a7 a9, hnm3,
      Function.update_of_ne a2, Function.update_of_ne a1]
  have hhead_u_lt : (halves e.u).headD 0 < 2 * b.m + 1 := by
    cases h_eu : halves e.u with
    | nil => simp
    | cons y ys => exact helb_u y (h_eu ▸ List.mem_cons_self)
  have hhead_v_lt : (halves e.v).headD 0 < 2 * b.m + 1 := by
    cases h_ev : halves e.v with
    | nil => simp
    | cons y ys => exact helb_v y (h_ev ▸ List.mem_cons_self)
  have h_s2_of_below : ∀ addr, addr < b.hSlot1Base + b.m → s6.nm addr = s2.nm addr := by
    intro addr ha
    have ha_deg : addr < b.degHBase := lt_of_lt_of_le ha hd_degH
    have ha_hd : addr < b.headHBase := lt_of_lt_of_le ha_deg (le_trans (Nat.le_add_right _ _) hd_headH)
    have ha_nx : addr < b.nextHBase := lt_of_lt_of_le ha_hd (le_trans (Nat.le_add_right _ _) hd_nextH)
    have ha_pv : addr < b.prevHBase := lt_of_lt_of_le ha_nx (le_trans (Nat.le_add_right _ _) hd_prevH)
    exact hs6_eq_s2 addr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have h_s2_of_above : ∀ addr, b.edgeIdBase ≤ addr → s6.nm addr = s.nm addr := by
    intro addr ha
    have ha_pv : b.prevHBase + (2 * b.m + 1) ≤ addr := le_trans hd_edgeId ha
    have ha_nx : b.nextHBase + (2 * b.m + 1) ≤ addr :=
      le_trans (le_trans hd_prevH (Nat.le_add_right _ _)) ha_pv
    have ha_hd : b.headHBase + b.n ≤ addr :=
      le_trans (le_trans hd_nextH (Nat.le_add_right _ _)) ha_nx
    have ha_deg : b.degHBase + b.n ≤ addr :=
      le_trans (le_trans hd_headH (Nat.le_add_right _ _)) ha_hd
    rw [hs6_eq_s2 addr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]
    rw [hnm2,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      show s1'.nm addr = s1.nm addr from rfl, hnm1]
  refine ⟨by simp [arithmeticAt, hpc6], hh6, fun r hr => ?_, fun r hr1 hr2 => ?_, fun r hr => ?_,
      hrr_final, h_s2_of_above, fun addr ha => ?_, ?_⟩
  · exact (hr90_6 r (by omega)).trans ((hr90_5 r (by omega)).trans
      ((hr90_4 r (by omega)).trans ((hr20_3 r hr).trans ((hr20_2 r hr).trans (hr20_1 r hr)))))
  · exact (hr90_6 r (by omega)).trans ((hr90_5 r (by omega)).trans
      ((hr90_4 r hr2).trans ((hr40_3 r hr1 hr2).trans ((hr40_2 r hr1).trans (hr40_1 r hr1)))))
  · change s6.nr r = s.nr r
    have hr100_5 : ∀ r, 100 ≤ r → s5.nr r = s4'.nr r := fun r hr =>
      hs5 ▸ iterate_nr_ge100_of insertMidCode (by decide) 2 s4' r hr
    exact (hr100_6 r hr).trans ((hr100_5 r hr).trans
      ((hr100_4 r hr).trans ((hr100_3 r hr).trans ((hr40_2 r (by omega)).trans (hr40_1 r (by omega))))))
  · change s6.rm addr = s.rm addr
    rw [hrm_final, Function.update_of_ne (by omega)]
  · change SampledGraphInv b G (H ++ [idx])
      (Function.update (Function.update halves e.u ((2 * idx + 1) :: halves e.u))
        e.v ((2 * idx + 2) :: halves e.v))
      (Function.update w idx wNew) s6.nm s6.rm
    refine ⟨hinv.validG, hinv.gm, List.nodup_append.mpr ⟨hinv.nodupH, List.nodup_singleton idx,
      fun a ha _ hb => by simp at hb; subst hb; exact fun hc => hnot (hc ▸ ha)⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- memG
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hinv.memG x hx
      · exact hidx
    -- len_eq
    · rw [h_s2_of_below 0 (by omega), show s2.nm 0 = s2'.nm 0 from rfl, hnm2,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
      simp
    -- slot_eq
    · intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      rw [h_s2_of_below (b.slotIdxBase + k) (by omega),
        show s2.nm (b.slotIdxBase + k) = s2'.nm (b.slotIdxBase + k) from rfl, hnm2,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      by_cases hkl : k < H.length
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), show s1'.nm (b.slotIdxBase + k) = s1.nm _ from rfl,
          hnm1, hinv.slot_eq k hkl]
        rw [List.getElem_append_left hkl]
      · have hke : k = H.length := by omega
        subst hke
        rw [Function.update_of_ne (by omega), Function.update_self]
        simp
    -- hSlot1_in
    · intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hkl : k < H.length
      · rw [List.getElem_append_left hkl]
        have hmem_m : H[k] < b.m := lt_of_lt_of_le (hinv.memG _ (List.getElem_mem hkl)) hgm
        have hne_idx : H[k] ≠ idx := fun hc => hnot (hc ▸ List.getElem_mem hkl)
        rw [h_s2_of_below _ (Nat.add_lt_add_left hmem_m _), hnm2,
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          show s1'.nm _ = s1.nm _ from rfl, hnm1]
        exact hinv.hSlot1_in k hkl
      · have hke : k = H.length := by omega
        subst hke
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        rw [h_s2_of_below _ (Nat.add_lt_add_left hidx_m _), hnm2,
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
    -- hSlot1_out
    · intro j hj hjn
      have hjm : j < b.m := lt_of_lt_of_le hj hgm
      have hjH : j ∉ H := fun hc => hjn (List.mem_append_left [idx] hc)
      have hjidx : j ≠ idx := fun hc => hjn (List.mem_append_right H (List.mem_singleton.mpr hc))
      rw [h_s2_of_below _ (Nat.add_lt_add_left hjm _), hnm2,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        show s1'.nm _ = s1.nm _ from rfl, hnm1]
      exact hinv.hSlot1_out j hj hjH
    -- out_edge
    · intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      have hk_m : k < b.m := by omega
      have hk1_lt : 3 * k + 1 < b.hSlot1Base + b.m := by
        have := hd_SlotIdx; have := hd_hSlot1; omega
      have hk2_lt : 3 * k + 2 < b.hSlot1Base + b.m := by
        have := hd_SlotIdx; have := hd_hSlot1; omega
      have hk3_lt : 3 * k + 3 < b.hSlot1Base + b.m := by
        have := hd_SlotIdx; have := hd_hSlot1; omega
      rw [h_s2_of_below (3 * k + 1) hk1_lt, h_s2_of_below (3 * k + 2) hk2_lt,
        h_s2_of_below (3 * k + 3) hk3_lt, hrm_final]
      by_cases hkl : k < H.length
      · have h_get : (H ++ [idx])[k] = H[k] := List.getElem_append_left hkl
        have hne_idx : H[k] ≠ idx := fun hc => hnot (hc ▸ List.getElem_mem hkl)
        have ho := hinv.out_edge k hkl
        simp only [h_get]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [congrFun hnm2 _,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            show s1'.nm _ = s1.nm _ from rfl, congrFun hnm1 _]
          exact ho.1
        · rw [congrFun hnm2 _,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            show s1'.nm _ = s1.nm _ from rfl, congrFun hnm1 _]
          exact ho.2.1
        · rw [congrFun hnm2 _,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            show s1'.nm _ = s1.nm _ from rfl, congrFun hnm1 _]
          exact ho.2.2.1
        · rw [Function.update_of_ne (by omega), Function.update_of_ne hne_idx, ho.2.2.2]
      · have hke : k = H.length := by omega
        subst hke
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [congrFun hnm2 _,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        · rw [congrFun hnm2 _,
            Function.update_of_ne (by omega), Function.update_self]
        · rw [congrFun hnm2 _, Function.update_self]
        · simp
    -- edge_tables
    · intro j hj
      rw [h_s2_of_above _ (by omega), h_s2_of_above _ (by omega), h_s2_of_above _ (by omega),
        h_s2_of_above _ (by omega), h_s2_of_above _ (by omega)]
      exact hinv.edge_tables j hj
    -- deg_eq
    · intro wv hwv
      by_cases hwu : wv = e.u
      · subst wv
        have hdeg_pv : b.degHBase + b.n ≤ b.prevHBase := by
          have := hd_headH; have := hd_nextH; have := hd_prevH; omega
        have heq_deg : s6.nm (b.degHBase + e.u) = s3.nm (b.degHBase + e.u) := by
          rw [hframe6 _ (by omega) (by omega) (by omega) (by omega),
            show s5'.nm (b.degHBase + e.u) = s5.nm (b.degHBase + e.u) from rfl, hnm5,
            show s4'.nm (b.degHBase + e.u) = s4.nm (b.degHBase + e.u) from rfl,
            hframe4 _ (by omega) (by omega) (by omega) (by omega)]
        rw [heq_deg, show s3'.nm _ = s3.nm _ from rfl]
        rw [hnm3, Function.update_of_ne (by omega), Function.update_self,
          Function.update_of_ne huv, Function.update_self]
        simp
      · by_cases hwv_eq : wv = e.v
        · subst wv
          have hdeg_pv : b.degHBase + b.n ≤ b.prevHBase := by
            have := hd_headH; have := hd_nextH; have := hd_prevH; omega
          have heq_deg : s6.nm (b.degHBase + e.v) = s3.nm (b.degHBase + e.v) := by
            rw [hframe6 _ (by omega) (by omega) (by omega) (by omega),
              show s5'.nm (b.degHBase + e.v) = s5.nm (b.degHBase + e.v) from rfl, hnm5,
              show s4'.nm (b.degHBase + e.v) = s4.nm (b.degHBase + e.v) from rfl,
              hframe4 _ (by omega) (by omega) (by omega) (by omega)]
          rw [heq_deg, hnm3, Function.update_self, Function.update_self]
          simp
        · rw [hs6_eq_s2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)]
          rw [show s2.nm _ = s2'.nm _ from rfl, hnm2,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), hnm1,
            Function.update_of_ne hwv_eq, Function.update_of_ne hwu]
          exact hinv.deg_eq wv hwv
    -- half_inv
    · intro wv hwv
      by_cases hwu : wv = e.u
      · subst wv
        rw [Function.update_of_ne huv, Function.update_self]
        have h_u_frame : ∀ addr,
            (addr = b.headHBase + e.u ∨
             (∃ x ∈ (2 * idx + 1) :: halves e.u, addr = b.nextHBase + x) ∨
             (∃ x ∈ (2 * idx + 1) :: halves e.u, addr = b.prevHBase + x)) →
            s6.nm addr = s4.nm addr := by
          intro addr ha
          have hxb : ∀ x ∈ (2 * idx + 1) :: halves e.u, x < 2 * b.m + 1 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact helb_u x hx
          rw [hframe6 addr]
          · rw [show s5'.nm addr = s5.nm addr from rfl, hnm5]
          · rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
              (have := hxb x hx; omega); (have := hxb x hx; omega)]
          · rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
            · omega
            · intro hc
              have hx_eq : x = 2 * idx + 2 := by omega
              subst hx_eq
              rcases List.mem_cons.mp hx with hbad | hbad
              · omega
              · obtain ⟨j, hj, _, ⟨h1, _⟩ | ⟨h2, _⟩⟩ := (hinv.half_spec e.u hu_bnd _).mp hbad
                · omega
                · exact hnot (by rw [show idx = j by omega]; exact hj)
            · have := hxb x hx; omega
          · rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
            · omega
            · have := hxb x hx; omega
            · intro hc
              have hx_eq : x = 2 * idx + 2 := by omega
              subst hx_eq
              rcases List.mem_cons.mp hx with hbad | hbad
              · omega
              · obtain ⟨j, hj, _, ⟨h1, _⟩ | ⟨h2, _⟩⟩ := (hinv.half_spec e.u hu_bnd _).mp hbad
                · omega
                · exact hnot (by rw [show idx = j by omega]; exact hj)
          · rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
            · omega
            · have := hxb x hx; have := hhead_v_lt; omega
            · intro hc
              have hx_eq : x = (halves e.v).headD 0 := by omega
              rcases List.mem_cons.mp hx with hbad | hbad
              · cases h_ev : halves e.v with
                | nil => rw [h_ev] at hx_eq; simp at hx_eq; omega
                | cons y ys =>
                  rw [h_ev, List.headD_cons] at hx_eq
                  have hmem_v : 2 * idx + 1 ∈ halves e.v := by
                    rw [← hbad, hx_eq, h_ev]; exact List.mem_cons_self
                  obtain ⟨j, hj, _, ⟨h1, _⟩ | ⟨h2, _⟩⟩ := (hinv.half_spec e.v hv_bnd _).mp hmem_v
                  · exact hnot (by rw [show idx = j by omega]; exact hj)
                  · omega
              · cases h_ev : halves e.v with
                | nil =>
                  rw [h_ev] at hx_eq; simp at hx_eq
                  exact (hhalf4.pos x (List.mem_cons_of_mem _ hbad)).ne' hx_eq
                | cons y ys =>
                  rw [h_ev, List.headD_cons] at hx_eq
                  exact sampledGraph_halves_disjoint hinv hu_bnd hv_bnd huv (by rw [hx_eq] at hbad; exact hbad)
                    (h_ev ▸ List.mem_cons_self)
        refine ⟨hhalf4.nodup, hhalf4.pos, ?_, ?_, ?_⟩
        · rw [h_u_frame _ (Or.inl rfl), hhalf4.head_eq]
        · intro x hx; rw [h_u_frame _ (Or.inr (Or.inl ⟨x, hx, rfl⟩)), hhalf4.next_eq x hx]
        · intro x hx; rw [h_u_frame _ (Or.inr (Or.inr ⟨x, hx, rfl⟩)), hhalf4.prev_eq x hx]
      · by_cases hwv_eq : wv = e.v
        · subst wv; rw [Function.update_self]; exact hhalf6
        · rw [Function.update_of_ne hwv_eq, Function.update_of_ne hwu]
          have heq_w : ∀ addr, (addr = b.headHBase + wv ∨
              (∃ x ∈ halves wv, addr = b.nextHBase + x) ∨
              (∃ x ∈ halves wv, addr = b.prevHBase + x)) → s6.nm addr = s.nm addr := by
            intro addr ha
            have hxb : ∀ x ∈ halves wv, x < 2 * b.m + 1 := fun x hx =>
              (sampledGraph_half_bound hinv hwv hx).2
            have hnot_1 : ∀ x ∈ halves wv, x ≠ 2 * idx + 1 := by
              intro x hx hc
              obtain ⟨j, hj, _, ⟨hj1, _⟩ | ⟨hj2, _⟩⟩ := (hinv.half_spec wv hwv x).mp hx
              · exact hnot (by rw [show idx = j by omega]; exact hj)
              · omega
            have hnot_2 : ∀ x ∈ halves wv, x ≠ 2 * idx + 2 := by
              intro x hx hc
              obtain ⟨j, hj, _, ⟨hj1, _⟩ | ⟨hj2, _⟩⟩ := (hinv.half_spec wv hwv x).mp hx
              · omega
              · exact hnot (by rw [show idx = j by omega]; exact hj)
            have hne_hu : ∀ x ∈ halves wv, x ≠ (halves e.u).headD 0 := by
              intro x hx
              cases h_eu : halves e.u with
              | nil => exact (sampledGraph_half_bound hinv hwv hx).1.ne'
              | cons y ys =>
                simp only [List.headD_cons]
                intro hc; subst hc
                exact sampledGraph_halves_disjoint hinv hwv hu_bnd hwu hx
                  (h_eu ▸ List.mem_cons_self)
            have hne_hv : ∀ x ∈ halves wv, x ≠ (halves e.v).headD 0 := by
              intro x hx
              cases h_ev : halves e.v with
              | nil => exact (sampledGraph_half_bound hinv hwv hx).1.ne'
              | cons y ys =>
                simp only [List.headD_cons]
                intro hc; subst hc
                exact sampledGraph_halves_disjoint hinv hwv hv_bnd hwv_eq hx
                  (h_ev ▸ List.mem_cons_self)
            have h_gt_deg : b.degHBase + b.n ≤ addr := by
              rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
              · exact le_trans hd_headH (Nat.le_add_right _ _)
              · have := hxb x hx; exact le_trans hd_headH (le_trans (Nat.le_add_right _ _) (le_trans hd_nextH (Nat.le_add_right _ _)))
              · have := hxb x hx; exact le_trans hd_headH (le_trans (Nat.le_add_right _ _) (le_trans hd_nextH (le_trans (Nat.le_add_right _ _) (le_trans hd_prevH (Nat.le_add_right _ _)))))
            rw [hs6_eq_s2 addr (by omega) (by omega)
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega; (have := hxb x hx; omega); (have := hxb x hx; omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega; (have := hxb x hx; omega); (have := hxb x hx; omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
                exact fun hc => hnot_1 x hx (by omega); (have := hxb x hx; omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega;
                exact fun hc => hnot_2 x hx (by omega); (have := hxb x hx; omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega; (have := hxb x hx; omega);
                exact fun hc => hnot_1 x hx (by omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega; (have := hxb x hx; omega);
                exact fun hc => hnot_2 x hx (by omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega; (have := hxb x hx; have := hhead_u_lt; omega);
                exact fun hc => hne_hu x hx (by omega)])
              (by rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> [omega; (have := hxb x hx; have := hhead_v_lt; omega);
                exact fun hc => hne_hv x hx (by omega)])]
            have h_above_slot : b.hSlot1Base + b.m ≤ addr := by
              have := hd_degH; have := hd_headH; omega
            have h_above_slot0 : 0 < addr := by
              have := hd_SlotIdx; have := hd_hSlot1; omega
            have h_above_3m : 3 * H.length + 3 < addr := by
              have := hd_SlotIdx; have := hd_hSlot1; omega
            rw [hnm2,
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              show s1'.nm addr = s1.nm addr from rfl, hnm1]
          have hi := hinv.half_inv wv hwv
          refine ⟨hi.nodup, hi.pos, ?_, ?_, ?_⟩
          · rw [heq_w _ (Or.inl rfl), hi.head_eq]
          · intro x hx; rw [heq_w _ (Or.inr (Or.inl ⟨x, hx, rfl⟩)), hi.next_eq x hx]
          · intro x hx; rw [heq_w _ (Or.inr (Or.inr ⟨x, hx, rfl⟩)), hi.prev_eq x hx]
    -- half_spec
    · intro wv hwv h
      by_cases hwu : wv = e.u
      · subst wv
        rw [Function.update_of_ne huv, Function.update_self, List.mem_cons, hinv.half_spec e.u hu_bnd]
        constructor
        · rintro (rfl | ⟨i, hi, hlt, hp⟩)
          · exact ⟨idx, List.mem_append_right H (List.mem_singleton.mpr rfl), hidx, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨i, List.mem_append_left [idx] hi, hlt, hp⟩
        · rintro ⟨i, hi, hlt, ⟨rfl, h1⟩ | ⟨rfl, h2⟩⟩
          · rw [List.mem_append, List.mem_singleton] at hi
            rcases hi with hi | rfl
            · exact Or.inr ⟨i, hi, hlt, Or.inl ⟨rfl, h1⟩⟩
            · exact Or.inl rfl
          · rw [List.mem_append, List.mem_singleton] at hi
            rcases hi with hi | rfl
            · exact Or.inr ⟨i, hi, hlt, Or.inr ⟨rfl, h2⟩⟩
            · exact absurd h2 huv.symm
      · by_cases hwv_eq : wv = e.v
        · subst wv
          rw [Function.update_self, List.mem_cons, hinv.half_spec e.v hv_bnd]
          constructor
          · rintro (rfl | ⟨i, hi, hlt, hp⟩)
            · exact ⟨idx, List.mem_append_right H (List.mem_singleton.mpr rfl), hidx, Or.inr ⟨rfl, rfl⟩⟩
            · exact ⟨i, List.mem_append_left [idx] hi, hlt, hp⟩
          · rintro ⟨i, hi, hlt, ⟨rfl, h1⟩ | ⟨rfl, h2⟩⟩
            · rw [List.mem_append, List.mem_singleton] at hi
              rcases hi with hi | rfl
              · exact Or.inr ⟨i, hi, hlt, Or.inl ⟨rfl, h1⟩⟩
              · exact absurd h1 huv
            · rw [List.mem_append, List.mem_singleton] at hi
              rcases hi with hi | rfl
              · exact Or.inr ⟨i, hi, hlt, Or.inr ⟨rfl, h2⟩⟩
              · exact Or.inl rfl
        · rw [Function.update_of_ne hwv_eq, Function.update_of_ne hwu, hinv.half_spec wv hwv]
          constructor
          · rintro ⟨i, hi, hlt, hp⟩
            exact ⟨i, List.mem_append_left [idx] hi, hlt, hp⟩
          · rintro ⟨i, hi, hlt, ⟨rfl, h1⟩ | ⟨rfl, h2⟩⟩
            · rw [List.mem_append, List.mem_singleton] at hi
              rcases hi with hi | rfl
              · exact ⟨i, hi, hlt, Or.inl ⟨rfl, h1⟩⟩
              · exact absurd h1.symm hwu
            · rw [List.mem_append, List.mem_singleton] at hi
              rcases hi with hi | rfl
              · exact ⟨i, hi, hlt, Or.inr ⟨rfl, h2⟩⟩
              · exact absurd h2.symm hwv_eq

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem ValidActiveTree.of_agree_below {rm rm' : ℕ → ℝ} {base : ℕ} {alive : ℕ → Bool}
    (d node : ℕ) (hv : ValidActiveTree rm base alive d node)
    (hrm : ∀ x < 2 ^ d * (node + 1), rm' (base + x) = rm (base + x)) :
    ValidActiveTree rm' base alive d node := by
  induction d generalizing node with
  | zero =>
    change rm' (base + node) = _
    rw [hrm node (by simp)]; exact hv
  | succ d ih =>
    refine ⟨?_, ih (2 * node) hv.2.1 ?_, ih (2 * node + 1) hv.2.2 ?_⟩
    · change rm' (base + node) = _
      have hn : node < 2 ^ (d + 1) * (node + 1) := by
        have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      rw [hrm node hn]; exact hv.1
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1) := hx
        _ ≤ 2 ^ d * (2 * node + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * 2 ^ d * (node + 1) := by ring
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1 + 1) := hx
        _ = 2 * 2 ^ d * (node + 1) := by ring

private theorem addAlongRankPath_outside (mem : ℕ → ℝ) (base addr : ℕ) (δ : ℝ)
    (path : List ℕ) (h : ∀ x ∈ path, addr ≠ base+x) :
    addAlongRankPath mem base δ path addr = mem addr := by
  induction path generalizing mem with
  | nil => rfl
  | cons x rest ih =>
    rw [addAlongRankPath,ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    exact Function.update_of_ne (h x List.mem_cons_self) _ _

/-- Execute both endpoint deletions inside an online program. Each tree's new
counts agree with the old active leaves after removing the deleted edge.
Memory outside the two paths, including sampled output weights, is preserved. -/
private theorem online_deleteEndpointTrees (beforeCode suffix : OnlineProgram)
    (n m b T : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (a : ArithmeticState)
    (u v lu lv du dv : ℕ) (pu pv : List ℕ) (au av : ℕ → Bool)
    (hu : pu ≠ []) (hv : pv ≠ []) (hdu : pu.Nodup) (hdv : pv.Nodup)
    (hpc : a.pc = 0) (hh : a.halted = false) (hdone : s.done = false) (h0 : a.nr 0 = 0)
    (h70 : a.nr 70 = u) (h71 : a.nr 71 = lu) (h74 : a.nr 74 = v) (h75 : a.nr 75 = lv)
    (hd : a.rr 70 = -1)
    (hU : RankParentChain a.nm u lu pu) (hV : RankParentChain a.nm v lv pv)
    (hvalidU : ValidActiveTree a.rm u au du 1) (hvalidV : ValidActiveTree a.rm v av dv 1)
    (hmarkU : MarksActiveAncestors au lu pu du 1) (hmarkV : MarksActiveAncestors av lv pv dv 1)
    (hUV : ∀ x < 2^du*2, ∀ y ∈ pv, u+x ≠ v+y)
    (hVU : ∀ x < 2^dv*2, ∀ y ∈ pu, v+x ≠ u+y) :
    let k := 6*(pu.length+pv.length)+4
    let t := (onlineStep (placedOnlineBlock beforeCode deleteEndpointPaths suffix)
      n m b T η G dec S ω)^[k] {s with machine := arithmeticAt beforeCode.length a}
    t.machine.pc = beforeCode.length+16 ∧ t.machine.halted = false ∧
      t.machine.nm = a.nm ∧ t.work = s.work+k ∧ t.history = s.history ∧
      t.G = s.G ∧ t.message = s.message ∧ t.outputs = s.outputs ∧ t.done = false ∧
      ValidActiveTree t.machine.rm u (Function.update au lu false) du 1 ∧
      ValidActiveTree t.machine.rm v (Function.update av lv false) dv 1 ∧
      ∀ addr, (∀ x ∈ pu, addr ≠ u+x) → (∀ x ∈ pv, addr ≠ v+x) → t.machine.rm addr = a.rm addr := by
  dsimp only
  obtain ⟨hp,hr,hn,hm⟩ := deleteEndpointPaths_correct a u v lu lv pu pv hu hv hpc hh h0
    h70 h71 h74 h75 hd hU hV
  rw [placed_online_iterate beforeCode suffix deleteEndpointPaths n m b T _ η G dec S ω s a hdone hr]
  refine ⟨congrArg (beforeCode.length+·) hp,hr,hn,rfl,rfl,rfl,rfl,rfl,hdone,?_,?_,?_⟩
  · apply ValidActiveTree.of_agree_below _ _ (rankTree_counts_after_removal _ _ _ _ _ _ _ hdu hvalidU hmarkU)
    intro x hx
    change ((arithmeticStep deleteEndpointPaths)^[_] a).rm (u+x) = _
    rw [hm]
    exact addAlongRankPath_outside _ _ _ _ _ (hUV x hx)
  · change ValidActiveTree ((arithmeticStep deleteEndpointPaths)^[_] a).rm _ _ _ _
    rw [hm]
    apply rankTree_counts_after_removal _ _ _ _ _ _ _ hdv _ hmarkV
    apply ValidActiveTree.of_agree_below _ _ hvalidV
    intro x hx
    exact addAlongRankPath_outside _ _ _ _ _ (hVU x hx)
  · intro addr h1 h2
    change ((arithmeticStep deleteEndpointPaths)^[_] a).rm addr = _
    rw [hm,addAlongRankPath_outside _ _ _ _ _ h2,addAlongRankPath_outside _ _ _ _ _ h1]

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

private theorem sampledBatch_cons (p : ℝ) (ω : ℕ → ℝ) (k : ℕ) (e : Edge) (es : Graph) :
    sampledBatch p ω k (e :: es) =
      (if ω k < p then [{e with weight := p⁻¹}] else []) ++ sampledBatch p ω (k + 1) es := by
  classical
  by_cases h : ω k < p <;> simp [sampledBatch, List.zipIdx_cons, h]

private theorem refreshRun_flushPending (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (exact : Bool) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (edges : Graph) (hpending : (budgetRefreshRun K m n G η t exact S ω i).pending = edges)
    (hstop : (budgetRefreshRun K m n G η t exact S ω i).stopped = false) :
    RefreshBoundary
      (budgetRefreshRun K m n G η t exact S ω i)
      (budgetRefreshRun K m n G η t exact S ω (i + edges.length))
      (sampledBatch (budgetSamplingRate K m η (initialMaxDegree n G)) ω i edges) := by
  classical
  induction edges generalizing i with
  | nil =>
    simpa [sampledBatch] using (show RefreshBoundary
      (budgetRefreshRun K m n G η t exact S ω i) (budgetRefreshRun K m n G η t exact S ω i) [] from
      ⟨hstop, hpending, rfl, by simp, rfl, rfl, rfl⟩)
  | cons e es ih =>
    let s := budgetRefreshRun K m n G η t exact S ω i
    let u := budgetRefreshRun K m n G η t exact S ω (i + 1)
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let head : Graph := if ω i < p then [{e with weight := p⁻¹}] else []
    have hUpdate : u.pending = es ∧ u.stopped = false ∧ u.live = s.live ∧
        u.H = s.H ++ head ∧ u.refreshes = s.refreshes ∧
        u.counterRepairs = s.counterRepairs ∧ u.deletions = s.deletions := by
      have hEq : u = budgetRefreshStep K m n G η t exact S ω i s := rfl
      rw [hEq]
      change s.pending = e :: es at hpending
      change s.stopped = false at hstop
      simp only [budgetRefreshStep, hstop, Bool.false_eq_true, ↓reduceIte, hpending]
      by_cases h : ω i < p <;> simp [p, head, h, hstop]
    rcases hUpdate with ⟨hpend, hst, hlive, hH, hr, hc, hd⟩
    have tail := ih (i + 1) hpend hst
    rw [List.length_cons, show i + (es.length + 1) = (i + 1) + es.length by omega]
    rw [sampledBatch_cons]
    exact ⟨tail.stopped, tail.pending, tail.live.trans hlive,
      by rw [tail.sparsifier, hH, List.append_assoc], tail.refreshes.trans hr,
      tail.counterRepairs.trans hc, tail.deletions.trans hd⟩

private theorem refreshRun_eq_of_stopped (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i j : ℕ) (hij : i ≤ j)
    (h : (budgetRefreshRun K m n G η t false S ω i).stopped = true) :
    budgetRefreshRun K m n G η t false S ω j = budgetRefreshRun K m n G η t false S ω i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, budgetRefreshRun, ih]
    simp [budgetRefreshStep, h]

end AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

end

section

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem referenceGapIndex_le (q : ℝ) (ω : ℕ → ℝ) (length : ℕ) :
    referenceGapIndex q ω length ≤ length := by
  unfold referenceGapIndex
  split
  · next h => exact (Nat.find_spec h).1.le
  · rfl

private theorem referenceGapIndex_eq_iff (q : ℝ) (ω : ℕ → ℝ) {length j : ℕ} (hj : j ≤ length) :
    referenceGapIndex q ω length = j ↔
      (∀ i < j, 1-q ≤ ω i) ∧ (j < length → ω j < 1-q) := by
  classical
  unfold referenceGapIndex
  split
  next h =>
    have hs := Nat.find_spec h
    constructor
    · intro he
      refine ⟨?_,fun _ => he ▸ hs.2⟩
      intro i hi
      by_contra! hn
      have hm := Nat.find_min' h ⟨hi.trans_le hj,hn⟩
      omega
    · rintro ⟨hf,ht⟩
      have hj' : j < length := by
        by_contra! hh
        exact (not_lt_of_ge (hf _ (hs.1.trans_le hh))) hs.2
      refine le_antisymm (Nat.find_min' h ⟨hj',ht hj'⟩) ?_
      by_contra! hn
      exact (not_lt_of_ge (hf _ hn)) hs.2
  next h =>
    constructor
    · intro he
      subst j
      exact ⟨fun i hi => le_of_not_gt (fun hn => h ⟨i,hi,hn⟩),
        fun hj => (lt_irrefl _ hj).elim⟩
    · rintro ⟨_,ht⟩
      exact le_antisymm (le_of_not_gt fun hj => h ⟨j,hj,ht hj⟩) hj

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem foldl_max_cast (l : List ℕ) (a : ℕ) :
    (l.map (Nat.cast : ℕ → ℝ)).foldl max (a : ℝ) = ((l.foldl max a : ℕ) : ℝ) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, ← Nat.cast_max]
    exact ih (max a x)

private theorem degree_eq_incident_length (n : ℕ) (G : Graph) (hG : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) (u : Fin n) :
    degree n G u = ((incident G u.val).length : ℝ) := by
  induction G with
  | nil => simp [degree, SpectralSparsify.Sampling.wDegree, pairWeights, incident]
  | cons e es ih =>
    have hG' : ValidGraph n es :=
      ⟨(List.nodup_cons.mp hG.1).2, fun f hf => hG.2 f (List.mem_cons_of_mem e hf)⟩
    have hw' : ∀ f ∈ es, f.weight = 1 := fun f hf => hw f (List.mem_cons_of_mem e hf)
    have ihe := ih hG' hw'
    obtain ⟨heu, hev, heuv, _⟩ := hG.2 e List.mem_cons_self
    have hew : e.weight = 1 := hw e List.mem_cons_self
    have hsplit : degree n (e :: es) u = degree n es u +
        ∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)
          then e.weight else 0 := by
      change (∑ v : Fin n, pairWeights n (e :: es) u v) =
        (∑ v : Fin n, pairWeights n es u v) + _
      simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      ring
    have hterm : (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)
          then e.weight else 0) = if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      by_cases h1 : e.u = u.val
      · rw [if_pos (Or.inl h1), Finset.sum_eq_single ⟨e.v, hev⟩]
        · simp [h1, hew]
        · intro v _ hvne
          have hvu : v.val ≠ e.v := fun h => hvne (Fin.ext h)
          have hu_ne : e.v ≠ u.val := by omega
          simp [hvu.symm, hu_ne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · by_cases h2 : e.v = u.val
        · rw [if_pos (Or.inr h2), Finset.sum_eq_single ⟨e.u, heu⟩]
          · simp [h2, hew]
          · intro v _ hvne
            have hvu : v.val ≠ e.u := fun h => hvne (Fin.ext h)
            simp [h1, hvu.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [if_neg (by tauto), Finset.sum_eq_zero]
          intro v _; simp [h1, h2]
    rw [hsplit, hterm, ihe]
    unfold incident
    by_cases hinc : e.u = u.val ∨ e.v = u.val
    · simp [hinc, add_comm]
    · simp [hinc]

private theorem initialMaxDegree_eq_natMax (n : ℕ) (G : Graph) (hG : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) :
    initialMaxDegree n G =
      (((List.range n).map fun u => (incident G u).length).foldl max 0 : ℕ) := by
  unfold initialMaxDegree
  have hof : List.ofFn (degree n G) =
      (List.range n).map (fun u => ((incident G u).length : ℝ)) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact degree_eq_incident_length n G hG hw ⟨i, by simpa using hi1⟩
  rw [hof, show (fun u => ((incident G u).length : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ (fun u => (incident G u).length) from rfl,
    ← List.map_map, show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, foldl_max_cast]

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem adaptiveStep_tail (q : ℝ) (k : ℕ) (ω : ℕ → ℝ) (i : ℕ) :
    (adaptiveStep q k ω).2 i = ω (adaptiveReadCount q k ω+i) := by cases k <;> rfl

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem deletionLookup_correct (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (id idx u v rootU rootV leafU leafV : ℕ)
    (hpc : s.machine.pc = 0) (hh : s.machine.halted = false) (hd : s.done = false)
    (hmsg : s.message = ([1,id],[]))
    (hid : s.machine.nm (s.machine.nr 119 + id) = idx+1)
    (hu : s.machine.nm (s.machine.nr 108 + idx) = u)
    (hv : s.machine.nm (s.machine.nr 109 + idx) = v)
    (hru : s.machine.nm (s.machine.nr 120 + u) = rootU)
    (hrv : s.machine.nm (s.machine.nr 120 + v) = rootV)
    (hlu : s.machine.nm (s.machine.nr 121 + idx) = leafU)
    (hlv : s.machine.nm (s.machine.nr 122 + idx) = leafV) :
    let t := (onlineStep deletionLookup n m 0 T η G true S ω)^[18] s
    t.machine.pc = 18 ∧ t.machine.halted = false ∧ t.done = false ∧
      t.machine.nr 0 = s.machine.nr 0 ∧ t.machine.nr 20 = idx ∧
      t.machine.nr 10 = u ∧ t.machine.nr 11 = v ∧
      t.machine.nr 70 = rootU ∧ t.machine.nr 71 = leafU ∧
      t.machine.nr 74 = rootV ∧ t.machine.nr 75 = leafV ∧ t.machine.rr 70 = -1 ∧
      (∀ r, 100 ≤ r → t.machine.nr r = s.machine.nr r) ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      t.work = s.work+18 ∧ t.history = s.history ∧ t.G = s.G ∧
      t.outputs = s.outputs ∧ t.message = s.message := by
  simp [Function.iterate_succ_apply',onlineStep,deletionLookup,arithmeticStep,hpc,hh,hd,
    hmsg,hid,hu,hv,hru,hrv,hlu,hlv]
  intro r hr
  simp [Function.update_apply,show r ≠ 14 by omega,show r ≠ 13 by omega,
    show r ≠ 20 by omega,show r ≠ 10 by omega,show r ≠ 11 by omega,
    show r ≠ 70 by omega,show r ≠ 71 by omega,show r ≠ 74 by omega,show r ≠ 75 by omega]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open Set

namespace AdaptiveRefresh.Main.RAMImplementation

/-- The uniform number sent to the RAM decodes to the first success in the
reference block. The interval convention includes 0 and excludes 1. -/
private theorem referenceGapDraw_decodes (q : ℝ) (ω : ℕ → ℝ) (l : ℕ)
    (hq : 0 < q) (hq' : q < 1) (hl : 0 < l) (hω : ∀ i, ω i ∈ Ico (0:ℝ) 1) :
    referenceGapDraw q ω l ∈ Ico (0:ℝ) 1 ∧
    geometricGap q (referenceGapDraw q ω l) l = referenceGapIndex q ω l := by
  let j := referenceGapIndex q ω l
  have hj : j ≤ l := referenceGapIndex_le _ _ _
  obtain ⟨hmiss,hhit⟩ := (referenceGapIndex_eq_iff q ω hj).mp (rfl : referenceGapIndex q ω l = j)
  let a : ℝ := if j < l then q^(j+1) else 0
  let b : ℝ := q^j
  let lo : ℝ := if j = 0 then 0 else 1-q
  let hi : ℝ := if j = 0 then 1-q else 1
  have hab : a < b := by
    dsimp [a,b]
    split
    · rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hq _) hq'
    · positivity
  have hω0 : lo ≤ ω 0 ∧ ω 0 < hi := by
    by_cases h : j = 0
    · simpa [lo,hi,h] using And.intro (hω 0).1 (h ▸ hhit (by omega))
    · simpa [lo,hi,h] using And.intro (hmiss 0 (by omega)) (hω 0).2
  have hw : 0 ≤ (ω 0-lo)/(hi-lo) := div_nonneg (by linarith [hω0.1]) (by linarith [hω0.1,hω0.2])
  have hw' : (ω 0-lo)/(hi-lo) < 1 := by
    apply (div_lt_one (by linarith [hω0.1,hω0.2] : 0 < hi-lo)).mpr
    linarith [hω0.2]
  have hval : referenceGapDraw q ω l ∈ Ico a b := by
    change a ≤ a+(b-a)*((ω 0-lo)/(hi-lo)) ∧ a+(b-a)*((ω 0-lo)/(hi-lo)) < b
    exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr hab.le) hw],
      by nlinarith only [mul_lt_mul_of_pos_left hw' (sub_pos.mpr hab)]⟩
  have hu : referenceGapDraw q ω l ∈ Ico (0:ℝ) 1 :=
    ⟨le_trans (by dsimp [a]; split <;> positivity) hval.1,
      hval.2.trans_le (pow_le_one₀ hq.le hq'.le)⟩
  refine ⟨hu,(gapWindow_iff q _ (l,j) ⟨hq.le,hq'.le⟩ hu hj).mp ?_⟩
  by_cases h : j < l <;> simpa [gapWindow,a,b,h] using hval

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem mem_le_foldl_max_nat {x a : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  have fold_le (z : ℕ) (m : List ℕ) : z ≤ m.foldl max z := by
    induction m generalizing z with
    | nil => exact le_rfl
    | cons w ws ihw => exact (le_max_left z w).trans (ihw _)
  induction l generalizing a with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (le_max_right a _).trans (fold_le _ ys)
    · exact ih hmem

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private def arithWritesOnly70to73 : ArithmeticInstruction → Bool
  | .natConst d _ | .natAdd d _ _ | .natSub d _ _ | .natLoad d _ => decide (70 ≤ d ∧ d ≤ 73)
  | .realConst d _ | .realAdd d _ _ | .realSub d _ _ | .realMul d _ _ | .realDiv d _ _ | .realLoad d _ =>
      decide (d = 71)
  | .natStore .. | .realStore .. | .natBranch .. | .realBranch .. | .jump .. | .halt => true

private theorem deleteEndpointPaths_instrs_ok :
    ∀ i ∈ deleteEndpointPaths, arithWritesOnly70to73 i = true := by
  decide

private theorem deleteEndpointPaths_regs_frame (k : ℕ) (s : ArithmeticState) :
    (∀ r, r < 70 ∨ 74 ≤ r → ((arithmeticStep deleteEndpointPaths)^[k] s).nr r = s.nr r) ∧
    (∀ r, r ≠ 71 → ((arithmeticStep deleteEndpointPaths)^[k] s).rr r = s.rr r) := by
  induction k generalizing s with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    have hstep :
        (∀ r, r < 70 ∨ 74 ≤ r → (arithmeticStep deleteEndpointPaths s).nr r = s.nr r) ∧
        (∀ r, r ≠ 71 → (arithmeticStep deleteEndpointPaths s).rr r = s.rr r) := by
      cases hh : s.halted with
      | true => simp [arithmeticStep, hh]
      | false =>
        cases hget : deleteEndpointPaths[s.pc]? with
        | none => simp [arithmeticStep, hh, hget]
        | some ins =>
          have hchk := deleteEndpointPaths_instrs_ok ins (List.mem_of_getElem? hget)
          cases ins <;> simp [arithWritesOnly70to73] at hchk <;> simp [arithmeticStep, hh, hget]
          all_goals exact fun r hr => Function.update_of_ne (by omega) _ _
    obtain ⟨hnr, hrr⟩ := ih (arithmeticStep deleteEndpointPaths s)
    rw [Function.iterate_succ_apply]
    exact ⟨fun r hr => (hnr r hr).trans (hstep.1 r hr), fun r hr => (hrr r hr).trans (hstep.2 r hr)⟩

private theorem deletionLookup_rr_frame (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) :
    ∀ k s (r : ℕ), r ≠ 70 →
      ((onlineStep deletionLookup n m 0 T η G true S ω)^[k] s).machine.rr r = s.machine.rr r := by
  intro k
  induction k with
  | zero => intro s r _; rfl
  | succ k ih =>
    intro s r hr
    have hstep : (onlineStep deletionLookup n m 0 T η G true S ω s).machine.rr r = s.machine.rr r := by
      unfold onlineStep
      dsimp only
      by_cases hhalt : s.done = true ∨ s.machine.halted = true
      · simp [hhalt]
      · simp only [if_neg hhalt]
        have hs_halted : s.machine.halted = false := by
          cases hh : s.machine.halted <;> simp_all
        cases hget : deletionLookup[s.machine.pc]? with
        | none => simp [hget]
        | some ins =>
          have hmem : ins ∈ deletionLookup := List.mem_of_getElem? hget
          simp only [deletionLookup, List.mem_cons, List.mem_nil_iff, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals simp [hget, hs_halted, arithmeticStep, Function.update_of_ne hr]
    rw [Function.iterate_succ_apply, ih _ r hr, hstep]

private theorem onlineDeletion_full (tail : OnlineProgram) (n m T : ℕ) (η : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (id idx u v bu bv lu lv du dv : ℕ) (pu pv : List ℕ) (au av : ℕ → Bool)
    (hpc : s.machine.pc = 0) (hh : s.machine.halted = false)
    (hdone : s.done = false) (h0 : s.machine.nr 0 = 0) (hmsg : s.message = ([1, id], []))
    (hid : s.machine.nm (s.machine.nr 119 + id) = idx + 1)
    (hu : s.machine.nm (s.machine.nr 108 + idx) = u)
    (hv : s.machine.nm (s.machine.nr 109 + idx) = v)
    (hru : s.machine.nm (s.machine.nr 120 + u) = bu)
    (hrv : s.machine.nm (s.machine.nr 120 + v) = bv)
    (hlu : s.machine.nm (s.machine.nr 121 + idx) = lu)
    (hlv : s.machine.nm (s.machine.nr 122 + idx) = lv)
    (hnu : pu ≠ []) (hnv : pv ≠ []) (hdu : pu.Nodup) (hdv : pv.Nodup)
    (hU : RankParentChain s.machine.nm bu lu pu) (hV : RankParentChain s.machine.nm bv lv pv)
    (hheapU : ∀ x ∈ pu, s.machine.nm (bu + x) = x / 2)
    (hheapV : ∀ x ∈ pv, s.machine.nm (bv + x) = x / 2)
    (hvalidU : ValidActiveTree s.machine.rm bu au du 1) (hvalidV : ValidActiveTree s.machine.rm bv av dv 1)
    (hmarkU : MarksActiveAncestors au lu pu du 1) (hmarkV : MarksActiveAncestors av lv pv dv 1)
    (hUV : ∀ x < 2 ^ du * 2, ∀ y ∈ pv, bu + x ≠ bv + y)
    (hVU : ∀ x < 2 ^ dv * 2, ∀ y ∈ pu, bv + x ≠ bu + y) :
    let k := 6 * (pu.length + pv.length) + 22
    let t := (onlineStep (onlineDeletion tail) n m 0 T η G true S ω)^[k] s
    k ≤ 6 * (lu.log2 + lv.log2 + 2) + 22 ∧
    t.machine.pc = 34 ∧ t.machine.halted = false ∧ t.done = false ∧
    t.machine.nm = s.machine.nm ∧ t.work = s.work + k ∧ t.history = s.history ∧
    t.G = s.G ∧ t.message = s.message ∧ t.outputs = s.outputs ∧
    ValidActiveTree t.machine.rm bu (Function.update au lu false) du 1 ∧
    ValidActiveTree t.machine.rm bv (Function.update av lv false) dv 1 ∧
    (∀ addr, (∀ x ∈ pu, addr ≠ bu + x) → (∀ x ∈ pv, addr ≠ bv + x) → t.machine.rm addr = s.machine.rm addr) ∧
    t.machine.nr 0 = 0 ∧ t.machine.nr 10 = u ∧ t.machine.nr 11 = v ∧
    (∀ r, 100 ≤ r → t.machine.nr r = s.machine.nr r) ∧
    (∀ r, r ≠ 70 → r ≠ 71 → t.machine.rr r = s.machine.rr r) := by
  dsimp only
  let step := onlineStep (onlineDeletion tail) n m 0 T η G true S ω
  let d := (onlineStep deletionLookup n m 0 T η G true S ω)^[18] s
  obtain ⟨hp1, hh1, hd1, hzero, _, h10d, h11d, h70, h71, h74, h75, hδ, h100d, hnm_d, hrm_d,
    hw_d, hhist_d, hG_d, ho_d, hmsg_d⟩ :=
    deletionLookup_correct n m T η G S ω s id idx u v bu bv lu lv hpc hh hdone hmsg hid hu hv hru hrv hlu hlv
  have hfirst : step^[18] s = d := by
    have he := OnlinePlacement.iterate_of_running [] deletionLookup
      (deleteEndpointPaths.map (OnlineInstruction.core ∘ relocateArithmetic 18) ++ tail)
      n m 0 T 18 η G true S ω s hh1
    have hidcode : deletionLookup.map (OnlinePlacement.relocateOnline 0) = deletionLookup := rfl
    simpa [d, step, onlineDeletion, placedOnlineBlock, List.append_assoc, arithmeticAt, hidcode,
      show deletionLookup.length = 18 from rfl] using he
  let a := { d.machine with pc := 0 }
  have hstart : { d with machine := arithmeticAt deletionLookup.length a } = d := by
    change d.machine.pc = 18 at hp1
    simp [a, arithmeticAt, show deletionLookup.length = 18 from rfl, ← hp1]
  have hUa : RankParentChain a.nm bu lu pu := by change RankParentChain d.machine.nm _ _ _; rwa [hnm_d]
  have hVa : RankParentChain a.nm bv lv pv := by change RankParentChain d.machine.nm _ _ _; rwa [hnm_d]
  have tu : ValidActiveTree a.rm bu au du 1 := by change ValidActiveTree d.machine.rm _ _ _ _; rwa [hrm_d]
  have tv : ValidActiveTree a.rm bv av dv 1 := by change ValidActiveTree d.machine.rm _ _ _ _; rwa [hrm_d]
  let k2 := 6 * (pu.length + pv.length) + 4
  have hsecond_tree := online_deleteEndpointTrees deletionLookup tail n m 0 T η G true S ω d a
    bu bv lu lv du dv pu pv au av hnu hnv hdu hdv rfl hh1 hd1 (hzero.trans h0)
    h70 h71 h74 h75 hδ hUa hVa tu tv hmarkU hmarkV hUV hVU
  dsimp only at hsecond_tree
  rw [hstart] at hsecond_tree
  obtain ⟨hpc2, hh2, hn2, hw2, hhist2, hG2, hmsg2, ho2, hd2, htU, htV, hother⟩ := hsecond_tree
  have hcostU := counter_path_depth _ _ _ _ hU hheapU
  have hcostV := counter_path_depth _ _ _ _ hV hheapV
  have hfr := deleteEndpointPaths_regs_frame k2 a
  have heq : (onlineStep (onlineDeletion tail) n m 0 T η G true S ω)^[6 * (pu.length + pv.length) + 22] s = step^[k2] d := by
    change step^[6 * (pu.length + pv.length) + 22] s = _
    rw [show 6 * (pu.length + pv.length) + 22 = k2 + 18 by omega, Function.iterate_add_apply, hfirst]
  rw [heq]
  have hpl_step : step^[k2] d =
      { d with machine := arithmeticAt 18 ((arithmeticStep deleteEndpointPaths)^[k2] a), work := d.work + k2 } := by
    have hpl := placed_online_iterate deletionLookup tail deleteEndpointPaths n m 0 T k2 η G true S ω d a hd1
      (by
        obtain ⟨_, hh_del, _, _⟩ := deleteEndpointPaths_correct a bu bv lu lv pu pv hnu hnv rfl hh1
          (hzero.trans h0) h70 h71 h74 h75 hδ hUa hVa
        exact hh_del)
    rw [hstart] at hpl
    rw [show deletionLookup.length = 18 from rfl] at hpl
    exact hpl
  refine ⟨by change 6 * (pu.length + pv.length) + 22 ≤ _; omega, hpc2, hh2, hd2, hn2.trans hnm_d,
    by rw [hpl_step]; dsimp only; rw [hw_d]; dsimp only [k2]; omega,
    hhist2.trans hhist_d, hG2.trans hG_d, hmsg2.trans hmsg_d, ho2.trans ho_d,
    htU, htV, fun addr h1 h2 => (hother addr h1 h2).trans (congrFun hrm_d addr), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpl_step]; change ((arithmeticStep deleteEndpointPaths)^[k2] a).nr 0 = 0
    rw [hfr.1 0 (Or.inl (by decide))]; exact hzero.trans h0
  · rw [hpl_step]; change ((arithmeticStep deleteEndpointPaths)^[k2] a).nr 10 = u
    rw [hfr.1 10 (Or.inl (by decide))]; exact h10d
  · rw [hpl_step]; change ((arithmeticStep deleteEndpointPaths)^[k2] a).nr 11 = v
    rw [hfr.1 11 (Or.inl (by decide))]; exact h11d
  · intro r hr
    rw [hpl_step]; change ((arithmeticStep deleteEndpointPaths)^[k2] a).nr r = s.machine.nr r
    rw [hfr.1 r (Or.inr (by omega))]; exact h100d r hr
  · intro r hr70 hr71
    rw [hpl_step]; change ((arithmeticStep deleteEndpointPaths)^[k2] a).rr r = s.machine.rr r
    rw [hfr.2 r hr71]
    exact deletionLookup_rr_frame n m T η G S ω 18 s r hr70

set_option maxRecDepth 8192 in
private theorem heapInitFront_nil_length (K : ℕ) : (heapInitFront K []).length = 532 := by
  have len409 : (forestInitFront K []).length = 409 := by
    have len294 : (indexedScanFront K []).length = 294 := rfl
    have hbf : buildForestEntry.length = 48 := rfl
    have hfa : forestAddressCode.length = 15 := rfl
    have hfp : forestParentCode.length = 11 := rfl
    have hfl : forestLeafTablesCode.length = 9 := rfl
    have hfc : (forestCapacityCode K).length = 28 := by
      simp [forestCapacityCode, placedArithBlock, log2Kernel, forestParamCode]
    have lenPre : (forestInitPrefix K).length = 115 := by
      simp [forestInitPrefix, placedOnlineBlock, forestPrepOnline, forestBuildArith,
        hfc, hfa, hfp, hfl, hbf]
    have hlay : forestInitFront K [] = indexedScanFront K [] ++
        (forestInitPrefix K).map (OnlinePlacement.relocateOnline 294) := by
      simp only [forestInitFront, forestInitTail, indexedScanFront, sampledScanFront,
        List.append_nil, List.append_assoc]
    rw [hlay, List.length_append, List.length_map, len294, lenPre]
  have h123 : heapInitCode.length = 123 := by
    simp [heapInitCode, heapAddrCode, counterHeapInitCode, degreeHeapInitCode]
    decide
  have hsplit : heapInitFront K [] =
      forestInitFront K [] ++ heapInitCode.map (OnlineInstruction.core ∘ relocateArithmetic 409) := by
    simp only [heapInitFront, heapInitTail, forestInitFront, forestInitTail,
      indexedScanFront, sampledScanFront, List.append_nil, List.append_assoc]
  rw [hsplit, List.length_append, List.length_map, len409, h123]

private theorem sampledRefreshProgram_split_tail (K : ℕ) :
    sampledRefreshProgram K = heapInitFront K [] ++ sampledLoopTail := by
  simp [sampledRefreshProgram, heapInitFront, forestInitFront, heapInitTail,
    forestInitTail, indexedScanFront, sampledScanFront, List.append_assoc]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- A packed RAM graph may change slot order during removal. Its edge records
after a repair agree, up to permutation, with removing and resampling the
reference incident edges at the same weight. -/
private theorem refresh_output_perm_of_edge_match {b : SampledBases} {G oldRef : Graph}
    {old new rem added : List ℕ} {halves halves' : ℕ → List ℕ} {w w' : ℕ → ℝ}
    {s t : ArithmeticState} {weight : ℝ} {u : ℕ} {sample : Graph}
    (hOld : SampledGraphInv b G old halves w s.nm s.rm)
    (hNew : SampledGraphInv b G new halves' w' t.nm t.rm)
    (hw : ∀ i ∈ old, w i = weight) (hw' : ∀ i ∈ new, w' i = weight)
    (href : (readOutput s).Perm oldRef) (hnew : new.Perm (rem ++ added))
    (hrem : rem.Perm (old.filter (fun i =>
      let e := G.getD i ⟨0,0,0,0⟩
      e.u ≠ u ∧ e.v ≠ u)))
    (hadded : added.map (fun i => G.getD i ⟨0,0,0,0⟩) = sample) :
    (readOutput t).Perm (removeIncident oldRef u ++ sample.map (fun e => {e with weight := weight})) := by
  let edge := fun i => G.getD i ⟨0,0,0,0⟩
  let weighted := fun e : Edge => { e with weight := weight }
  let keep := fun e : Edge => decide (e.u ≠ u ∧ e.v ≠ u)
  have hout {L hs ws} {a : ArithmeticState} (hi : SampledGraphInv b G L hs ws a.nm a.rm)
      (h : ∀ i ∈ L, ws i = weight) : readOutput a = L.map (weighted ∘ edge) := by
    rw [sampledGraph_readOutput hi]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply,weighted,edge,h i hi]
  have hRem' : (rem.map (weighted ∘ edge)).Perm (removeIncident oldRef u) := by
    have hp := href.filter keep
    rw [hout hOld hw, List.filter_map] at hp
    exact (hrem.map (weighted ∘ edge)).trans hp
  have hAdded' : added.map (weighted ∘ edge) = sample.map weighted := by
    rw [← List.map_map, ← hadded]
  rw [hout hNew hw']
  have h := hnew.map (weighted ∘ edge)
  rw [List.map_append,hAdded'] at h
  exact h.trans (hRem'.append_right _)

end AdaptiveRefresh.Main.RAMImplementation

end

section

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

/-- A clock tick strictly increases the draw count when the instruction is a draw. -/
private theorem awaitsRAMDraw_next {P : OnlineProgram} {s : InteractionState} {d : ℕ}
    (h : awaitsRAMDraw P s d) (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) :
    (onlineStep P n m 0 T η G true S ω s).history.2.2.length = d+1 := by
  obtain ⟨hd,hh,hl,r,hr⟩ := h
  simp [onlineStep,hd,hh,hr,hl]

private theorem interaction_drawCount_monotone (P : OnlineProgram) (n m T : ℕ) (η : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) :
    Monotone (fun k => (interaction P n m 0 T η G true S ω k).history.2.2.length) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold interaction
  rw [Function.iterate_succ_apply']
  apply onlineStep_drawCount_mono

/-- The controller returns the remaining gap length at the collector, and zero
at the initialization and counter draws. This equality uses only consumed draws. -/
private theorem sampledRAMMode_at_draw (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (k : ℕ) (past : List ℝ)
    (hp : ∀ i (hi : i < past.length), past[i] = ω i)
    (hr : awaitsRAMDraw (sampledRefreshProgram K)
      (interaction (sampledRefreshProgram K) n m 0 T η G true S ω k) past.length) :
    let z := interaction (sampledRefreshProgram K) n m 0 T η G true S ω k
    sampledRAMMode K n m T η G S past = if z.machine.pc = 717 then z.machine.nr 40 else 0 := by
  classical
  let P := sampledRefreshProgram K
  let τ := fun j => past.getD j 0
  let z := interaction P n m 0 T η G true S τ
  have he : z k = interaction P n m 0 T η G true S ω k := by
    apply interaction_tape_agree
    intro i hi
    have hlt := hi.trans_le hr.2.2.1.le
    simpa only [τ,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt,Option.getD_some] using hp i hlt
  have hk : awaitsRAMDraw P (z k) past.length := he ▸ hr
  have hex : ∃ j, awaitsRAMDraw P (z j) past.length := ⟨k,hk⟩
  have hfirst : Nat.find hex = k := by
    apply le_antisymm (Nat.find_min' hex hk)
    by_contra! hlt
    have hmono := interaction_drawCount_monotone P n m T η G S τ (Nat.succ_le_of_lt hlt)
    have hs := awaitsRAMDraw_next (Nat.find_spec hex) n m T η G S τ
    change (z (Nat.find hex + 1)).history.2.2.length ≤ (z k).history.2.2.length at hmono
    have hs' : (z (Nat.find hex + 1)).history.2.2.length = past.length + 1 := by
      change ((onlineStep P n m 0 T η G true S τ)^[Nat.find hex + 1] _).history.2.2.length = _
      rw [Function.iterate_succ_apply']; exact hs
    rw [hs',hk.2.2.1] at hmono
    omega
  change (if h : ∃ j, awaitsRAMDraw P (z j) past.length then
    if (z (Nat.find h)).machine.pc = 717 then (z (Nat.find h)).machine.nr 40 else 0 else 0) = _
  rw [dif_pos hex,hfirst,he]

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

/-- The encoding at index d only uses the first d RAM draws for its mode. -/
private theorem encoded_draw_and_cursor (q : ℝ) (mode : List ℝ → ℕ) (d extra : ℕ)
    (past : List ℝ) (ω : ℕ → ℝ) :
    let advance := fun (xs : List ℝ) y => xs ++ [y]
    let ram := adaptiveTapeCoupling q mode advance (d+1+extra) past ω
    let cur := referenceCursor q mode advance d past ω
    let block := mode (past ++ (List.range d).map ram)
    let raw := fun i => ω (cur+i)
    ram d = (adaptiveStep q block raw).1 ∧
    referenceCursor q mode advance (d+1) past ω = cur + adaptiveReadCount q block raw := by
  induction d generalizing ω past with
  | zero =>
    simp only [List.range_zero,List.map_nil,List.append_nil,referenceCursor,Nat.zero_add,
      Nat.add_zero,Nat.succ_add,adaptiveTapeCoupling,tapeCons]
    exact ⟨trivial,trivial⟩
  | succ d ih =>
    let r := adaptiveStep q (mode past) ω
    let new := past ++ [r.1]
    let advance := fun (xs : List ℝ) y => xs ++ [y]
    let tail := adaptiveTapeCoupling q mode advance (d+1+extra) new r.2
    let cur := referenceCursor q mode advance d new r.2
    let read := adaptiveReadCount q (mode past) ω
    have h := ih new r.2
    have he : ∀ i, r.2 (cur+i) = ω ((read+cur)+i) := by
      intro i
      rw [show r.2 (cur+i) = ω (read+(cur+i)) from adaptiveStep_tail _ _ _ _]
      rw [Nat.add_assoc]
    have hp : past ++ (List.range (d+1)).map (tapeCons (r.1,tail)) =
        new ++ (List.range d).map tail := by
      rw [List.range_succ_eq_map,List.map_cons,List.map_map]
      simp [Function.comp_def,new,tapeCons,List.append_assoc]
    dsimp only
    rw [show d + 1 + 1 + extra = (d+1+extra)+1 by omega]
    change tail d = (adaptiveStep q (mode (past ++ (List.range (d+1)).map (tapeCons (r.1,tail))))
      (fun i => ω ((read+cur)+i))).1 ∧
      read + referenceCursor q mode advance (d+1) new r.2 =
        read+cur+adaptiveReadCount q (mode (past ++ (List.range (d+1)).map (tapeCons (r.1,tail))))
          (fun i => ω ((read+cur)+i))
    rw [hp,← funext he,Nat.add_assoc]
    exact ⟨h.1,congrArg (read+·) h.2⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem split_positions (raw : ℕ → ℝ) (p : ℝ) (base off len g : ℕ)
    (hg : g ≤ len) (hm : ∀ j < g, p ≤ raw (base+off+j))
    (hh : g < len → raw (base+off+g) < p) :
    let take := fun j => decide (raw (base+j) < p)
    (List.range' off len).filter take = if g < len then
      (off+g) :: (List.range' (off+g+1) (len-g-1)).filter take else [] := by
  dsimp only
  have he : (List.range' off g).filter (fun j => decide (raw (base+j) < p)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨i,hi,hj⟩ := List.mem_range'.mp hj
    simpa [hj,Nat.add_assoc] using not_lt.mpr (hm i hi)
  by_cases h : g < len
  · rw [if_pos h]
    conv_lhs => rw [show len = g+(len-g) by omega,← List.range'_append_1]
    rw [List.filter_append,he,List.nil_append]
    conv_lhs => rw [show len-g = (len-g-1)+1 by omega,List.range'_succ]
    have hh' : raw (base + (off+g)) < p := by simpa only [Nat.add_assoc] using hh h
    simp [List.filter_cons,hh',Nat.add_assoc]
  · have hgl : g = len := by omega
    subst len
    simpa using he

/-- A block of compressed RAM draws consumes exactly one reference coordinate per
candidate and returns the positions accepted by the reference Bernoulli tests. -/
private theorem coupled_batch_positions (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (raw : ℕ → ℝ) (hu : ∀ i, raw i ∈ Set.Ico (0:ℝ) 1)
    (mode : List ℝ → ℕ) (N : ℕ) (base : ℕ) :
    let advance := fun (xs : List ℝ) y => xs ++ [y]
    let ram := adaptiveTapeCoupling q mode advance N [] raw
    let cur := fun d => referenceCursor q mode advance d [] raw
    ∀ len d off, d+len ≤ N → cur d = base+off →
      (∀ j rem, GapDrawAt q ram d len j rem → mode ((List.range j).map ram) = rem) →
      gapSelect q ram d off len = (List.range' off len).filter (fun j => decide (raw (base+j) < 1-q)) ∧
        cur (d+GuardedGapCollector.draws q ram d len) = base+off+len := by
  intro advance ram cur len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro d off hN hc hmode
    by_cases hz : len = 0
    · subst len; simp [gapSelect,GuardedGapCollector.draws,hc]
    have hl : 0 < len := Nat.pos_of_ne_zero hz
    let g := geometricGap q (ram d) len
    let suffix := fun j => raw (base+off+j)
    have hstep := encoded_draw_and_cursor q mode d (N-(d+1)) [] raw
    rw [show d+1+(N-(d+1)) = N by omega] at hstep
    dsimp only [List.nil_append] at hstep
    change ram d = (adaptiveStep q (mode ((List.range d).map ram)) (fun j => raw (cur d+j))).1 ∧
      cur (d+1) = cur d + adaptiveReadCount q (mode ((List.range d).map ram)) (fun j => raw (cur d+j)) at hstep
    rw [hmode d len (GapDrawAt.first hl),hc] at hstep
    have hval : ram d = referenceGapDraw q suffix len := by
      cases len with | zero => contradiction | succ l => exact hstep.1
    have hg : g = referenceGapIndex q suffix len := by
      dsimp only [g]; rw [hval]
      exact (referenceGapDraw_decodes q suffix len hq0 hq1 hl (fun _ => hu _)).2
    have hle : g ≤ len := hg ▸ referenceGapIndex_le _ _ _
    have hbits := (referenceGapIndex_eq_iff q suffix hle).mp hg.symm
    have hcur : cur (d+1) = base+off+min (g+1) len := by
      rw [hg]
      cases len with | zero => contradiction | succ l => exact hstep.2
    have hpos := split_positions raw (1-q) base off len g hle hbits.1 hbits.2
    rw [hpos]
    by_cases hit : g < len
    · let rem := len-g-1
      have hcd : cur (d+1) = base+(off+g+1) := by rw [hcur,Nat.min_eq_left (by omega)]; omega
      obtain ⟨hp,hr⟩ := ih rem (by dsimp [rem]; omega) (d+1) (off+g+1) (by dsimp [rem]; omega)
        hcd (fun j r hj => hmode j r (GapDrawAt.later hit hj))
      have hs : gapSelect q ram d off len = (off+g) :: gapSelect q ram (d+1) (off+g+1) rem := by
        conv_lhs => rw [gapSelect]
        exact if_pos hit
      have hd : GuardedGapCollector.draws q ram d len = 1+GuardedGapCollector.draws q ram (d+1) rem := by
        conv_lhs => rw [GuardedGapCollector.draws,dif_neg hz,dif_pos hit]
      rw [hs,hd,if_pos hit,hp,← Nat.add_assoc,hr]
      exact ⟨rfl,by dsimp [rem]; omega⟩
    · have hs : gapSelect q ram d off len = [] := by rw [gapSelect]; exact if_neg hit
      have hd : GuardedGapCollector.draws q ram d len = 1 := by rw [GuardedGapCollector.draws,dif_neg hz,dif_neg hit]
      rw [hs,hd,if_neg hit,hcur,Nat.min_eq_right (by omega)]
      exact ⟨rfl,rfl⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem mode_at_tick (K n m T k steps d pc : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (test : InteractionState → Prop)
    (hs : interaction (sampledRefreshProgram K) n m 0 T η G true S ω k = s)
    (r : ℕ) (hpc : (sampledRefreshProgram K)[pc]? = some (.uniform r))
    (mode : ℕ) (hv : ∀ a, test a → (if pc = 717 then a.machine.nr 40 else 0) = mode)
    (ht : DrawTick (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω) s steps d pc test) :
    sampledRAMMode K n m T η G S ((List.range d).map ω) = mode := by
  obtain ⟨i,_,hd,hh,hp,hc,htest⟩ := ht
  let P := sampledRefreshProgram K
  let a := (onlineStep P n m 0 T η G true S ω)^[i] s
  have he : interaction P n m 0 T η G true S ω (i+k) = a := by
    unfold interaction
    rw [Function.iterate_add_apply]
    change (onlineStep P n m 0 T η G true S ω)^[i] (interaction P n m 0 T η G true S ω k) = _
    rw [hs]
  have hw : awaitsRAMDraw P (interaction P n m 0 T η G true S ω (i+k)) ((List.range d).map ω).length := by
    rw [he,List.length_map,List.length_range]
    exact ⟨hd,hh,hc,r,by rw [show a.machine.pc = pc from hp]; exact hpc⟩
  have h := sampledRAMMode_at_draw K n m T η G S ω (i+k) _ (fun _ _ => by simp) hw
  change _ = (if (interaction P n m 0 T η G true S ω (i+k)).machine.pc = 717 then _ else 0) at h
  rw [he,show a.machine.pc = pc from hp] at h
  exact h.trans (hv a htest)

/-- On the actual program trace the contraction uses the reference counter draw,
then the collector returns precisely the successful reference edge positions. -/
private theorem sampled_coupled_repair_draws (K n m T N k steps d len : ℕ) (η q : ℝ)
    (G : Graph) (S : Strategy) (raw : ℕ → ℝ) (s : InteractionState)
    (hq0 : 0 < q) (hq1 : q < 1) (hu : ∀ i, raw i ∈ Set.Ico (0:ℝ) 1) (hN : d+1+len ≤ N) :
    let mode := sampledRAMMode K n m T η G S
    let advance := fun (xs : List ℝ) y => xs ++ [y]
    let ram := adaptiveTapeCoupling q mode advance N [] raw
    let cur := fun i => referenceCursor q mode advance i [] raw
    interaction (sampledRefreshProgram K) n m 0 T η G true S ram k = s →
    RepairDrawTrace (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ram) s steps d q ram len →
    ram d = raw (cur d) ∧
    gapSelect q ram (d+1) 0 len =
      (List.range' 0 len).filter (fun j => decide (raw (cur d+1+j) < 1-q)) ∧
    cur (d+1+GuardedGapCollector.draws q ram (d+1) len) = cur d+1+len := by
  intro mode advance ram cur hs ht
  have fetch (pc r : ℕ) (hp : pc = 582 ∧ r = 60 ∨ pc = 717 ∧ r = 41) :
      (sampledRefreshProgram K)[pc]? = some (.uniform r) := by
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rw [sampledRefreshProgram_split_tail,List.getElem?_append_right (by rw [heapInitFront_nil_length]; decide),
        heapInitFront_nil_length] <;> rfl
  have hm := mode_at_tick K n m T k steps d 582 η G S ram s _ hs 60 (fetch _ _ (Or.inl ⟨rfl,rfl⟩))
    0 (fun _ _ => rfl) ht.counter
  have h := encoded_draw_and_cursor q mode d (N-(d+1)) [] raw
  rw [show d+1+(N-(d+1)) = N by omega] at h
  change ram d = (adaptiveStep q (mode ([] ++ (List.range d).map ram)) (fun i => raw (cur d+i))).1 ∧
    cur (d+1) = cur d+adaptiveReadCount q (mode ([] ++ (List.range d).map ram)) (fun i => raw (cur d+i)) at h
  simp only [List.nil_append] at h
  change mode _ = 0 at hm
  rw [hm] at h
  have hc : cur (d+1) = cur d+1 := h.2
  refine ⟨by simpa [adaptiveStep] using h.1,?_⟩
  have hb := coupled_batch_positions q hq0 hq1 raw hu mode N (cur d+1) len (d+1) 0 hN
    (by simpa only [Nat.add_zero] using hc) (fun j rem hj => mode_at_tick K n m T k steps j 717 η G S ram s
      (fun z => z.machine.nr 40 = rem) hs 41 (fetch _ _ (Or.inr ⟨rfl,rfl⟩)) rem (fun _ hz => hz) (ht.gaps j rem hj))
  simpa only [Nat.add_zero] using hb

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem HeaderMatches.contract_counters {n : ℕ} {a b : RefreshState n} (h : HeaderMatches a b)
    (u : Fin n) (flag : Bool) (x : ℝ) :
    (contract u flag false x a).estimated = (contract u flag false x b).estimated := by
  simp [contract,h.live,h.counters]

/-- A flush processes only pending edges, leaving the estimated counters untouched. -/
private theorem budget_flush_estimated (K m n : ℕ) (G : Graph) (η : ℝ) (T : ℕ) (S : Strategy)
    (ω : ℕ → ℝ) (i : ℕ) (E : Graph)
    (hp : (budgetRefreshRun K m n G η T false S ω i).pending = E)
    (hs : (budgetRefreshRun K m n G η T false S ω i).stopped = false) :
    (budgetRefreshRun K m n G η T false S ω (i+E.length)).estimated =
    (budgetRefreshRun K m n G η T false S ω i).estimated := by
  induction E generalizing i with
  | nil => rfl
  | cons e es ih =>
    let s := budgetRefreshRun K m n G η T false S ω i
    let t := budgetRefreshRun K m n G η T false S ω (i+1)
    have h : t.pending = es ∧ t.stopped = false ∧ t.estimated = s.estimated := by
      change (budgetRefreshStep K m n G η T false S ω i s).pending = _ ∧ _
      change s.pending = e :: es at hp
      change s.stopped = false at hs
      simp [t,budgetRefreshRun,budgetRefreshStep,s] at hp hs ⊢
      all_goals simp_all
    rw [List.length_cons,show i+(es.length+1) = (i+1)+es.length by omega]
    exact (ih (i+1) h.1 h.2.1).trans h.2.2

private theorem zipIdx_by_rank (E : Graph) (k : ℕ) :
    E.zipIdx k = (List.range E.length).map (fun i => (E.getD i ⟨0,0,0,0⟩,k+i)) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  have hi : i < E.length := by simpa using h₁
  simp [List.getD_eq_getElem?_getD,hi,Nat.add_comm]

/-- Identifies the exact sampled edge records used by the compiled analytical flush. -/
private theorem sampledBatch_of_indices (p : ℝ) (ω : ℕ → ℝ) (k : ℕ) (E : Graph) :
    sampledBatch p ω k E =
      (((List.range' 0 E.length).filter (fun j => decide (ω (k+j) < p))).map
        (fun r => E.getD r ⟨0,0,0,0⟩)).map (fun e => {e with weight := p⁻¹}) := by
  rw [sampledBatch,zipIdx_by_rank,List.filter_map,List.map_map,List.map_map]
  simp [List.range_eq_range',Function.comp_def]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- The packed graph at the end of a repair matches the actual reference run
after it has processed all pending edges, including individual parallel IDs. -/
private theorem matched_repair_boundary (K m n T i : ℕ) (η : ℝ) (G : Graph) (S' : Strategy)
    (raw : ℕ → ℝ) (r model : RefreshState n) (u : Fin n) (flag : Bool)
    (s t : ArithmeticState) (H H' rem added ranks : List ℕ)
    (halves halves' : ℕ → List ℕ) (w w' : ℕ → ℝ) (est' : Fin n → ℝ)
    (same : HeaderMatches model r) (hs : r.stopped = false)
    (hrun : budgetRefreshRun K m n G η T false S' raw (i+1) = contract u flag false (raw i) r)
    (hOld : SampledGraphInv (canonicalSampledBases n m) G H halves w s.nm s.rm)
    (hNew : SampledGraphInv (canonicalSampledBases n m) G H' halves' w' t.nm t.rm)
    (hout : readOutput s = model.H)
    (hnew : H'.Perm (rem ++ added))
    (hrem : rem.Perm (H.filter (fun j =>
      let e := G.getD j ⟨0,0,0,0⟩
      e.u ≠ u.val ∧ e.v ≠ u.val)))
    (hadded : added.map (fun j => G.getD j ⟨0,0,0,0⟩) =
      ranks.map (fun j => (incident model.live u.val).getD j ⟨0,0,0,0⟩))
    (hest : est' = (contract u flag false (raw i) model).estimated) :
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let E := incident r.live u.val
    let next := budgetRefreshRun K m n G η T false S' raw (i+1+E.length)
    (∀ j ∈ H, w j = p⁻¹) → (∀ j ∈ H', w' j = p⁻¹) →
    ranks = (List.range' 0 E.length).filter (fun j => decide (raw (i+1+j) < p)) →
    HeaderMatches {model with H := readOutput t, estimated := est'} next ∧
    next.stopped = false ∧ next.pending = [] ∧ next.refreshes = r.refreshes+1 := by
  intro p E next hw hw' hranks
  let run := budgetRefreshRun K m n G η T false S' raw
  have hpend : (run (i+1)).pending = E := by rw [show run (i+1) = _ from hrun]; rfl
  have hstop : (run (i+1)).stopped = false := by rw [show run (i+1) = _ from hrun]; exact hs
  have hf := BudgetReplay.refreshRun_flushPending K m n G η T false S' raw (i+1) E hpend hstop
  have hest' := budget_flush_estimated K m n G η T S' raw (i+1) E hpend hstop
  have hr : (readOutput t).Perm (removeIncident r.H u.val ++ sampledBatch p raw (i+1) E) := by
    rw [sampledBatch_of_indices,← hranks]
    apply refresh_output_perm_of_edge_match hOld hNew hw hw' (hout ▸ same.sampled) hnew hrem
    simpa only [same.live] using hadded
  have hH : next.H = removeIncident r.H u.val ++ sampledBatch p raw (i+1) E := by
    rw [show next.H = _ from hf.sparsifier,hrun]; rfl
  have hl : next.live = r.live := by rw [show next.live = _ from hf.live,hrun]; rfl
  have hd : next.deletions = r.deletions := by rw [show next.deletions = _ from hf.deletions,hrun]; rfl
  have he : next.estimated = (contract u flag false (raw i) r).estimated := by
    rw [show next.estimated = _ from hest',hrun]
  refine ⟨⟨same.live.trans hl.symm,hH ▸ hr,hest.trans ((same.contract_counters u flag _).trans he.symm),
    same.deletions.trans hd.symm⟩,hf.stopped,hf.pending,?_⟩
  rw [show next.refreshes = _ from hf.refreshes,hrun]; rfl

end AdaptiveRefresh.Main.RAMImplementation

end

section

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

namespace CoupledInput

variable (e : CoupledInput)

namespace Node

variable {e} (a : Node e)

end Node

open AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

private theorem Aligned.before_horizon {e} {a : Node e} (h : e.Aligned a) (hs : (e.actual e.horizon).stopped = true) :
    a.index < e.horizon := by
  by_contra! hl
  have he := refreshRun_eq_of_stopped e.K e.m e.n e.G e.η e.T e.strategy e.raw _ _ hl hs
  have hfalse := h.active
  change (e.actual a.index).stopped = false at hfalse
  rw [show e.actual a.index = e.actual e.horizon from he, hs] at hfalse
  contradiction

private theorem Aligned.draws_le_index {e} {a : Node e} (h : e.Aligned a) : a.draws ≤ a.index := by
  rw [← h.cursor]
  exact (referenceCursor_strict e.q e.mode (fun xs y => xs++[y]) [] e.raw).id_le _

end CoupledInput

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

private theorem incident_cap {e : CoupledInput} (v : e.Valid) {L : Graph} (hl : L.Sublist e.G) (u : Fin e.n) :
    (incident L u.val).length ≤ e.G.length ∧ ((incident L u.val).length : ℝ) ≤ e.Δ := by
  have hsub : (incident L u.val).Sublist (incident e.G u.val) := hl.filter _
  refine ⟨(List.length_filter_le _ _).trans hl.length_le,?_⟩
  rw [show e.Δ = _ from initialMaxDegree_eq_natMax e.n e.G v.graph v.weights]
  exact_mod_cast hsub.length_le.trans (mem_le_foldl_max_nat (List.mem_map.mpr
    ⟨u.val,List.mem_range.mpr u.isLt,rfl⟩))

/-- The same repair argument serves counter repairs, degree repairs, and the repair
following an accepted deletion. The caller provides the corresponding reference transition. -/
private theorem align_repair {e : CoupledInput} (v : e.Valid) (a : e.Node) (ha : e.Aligned a)
    (horizon : (e.actual e.horizon).stopped = true)
    (src model : RefreshState e.n) (u : Fin e.n) (flag : Bool) (clock steps : ℕ)
    (start finish : InteractionState) (new rem added : List ℕ)
    (halves' : ℕ → List ℕ) (w' : ℕ → ℝ) (est' : Fin e.n → ℝ)
    (he : e.run clock = start) (srcOk : HeaderMatches model src)
    (hsel : e.actual (a.index+1) = contract u flag false (e.raw a.index) src)
    (hactive : src.stopped = false) (hrefresh : src.refreshes = a.r.refreshes)
    (hsub : model.live.Sublist e.G) (hH : a.model.H = model.H)
    (hnew : SampledGraphInv (canonicalSampledBases e.n e.m) e.G new halves' w' finish.machine.nm finish.machine.rm)
    (hw : ∀ j ∈ new, w' j = e.p⁻¹) (hperm : new.Perm (rem++added))
    (hrem : rem.Perm (a.H.filter fun j =>
      let edge := e.G.getD j ⟨0,0,0,0⟩
      edge.u ≠ u.val ∧ edge.v ≠ u.val)) :
    let len := (incident model.live u.val).length
    let selected := gapSelect e.q e.ram (a.draws+1) 0 len
    let stop := a.index+1+len
    RepairDrawTrace e.step start steps a.draws e.q e.ram len →
    added.map (fun j => e.G.getD j ⟨0,0,0,0⟩) =
      selected.map (fun j => (incident model.live u.val).getD j ⟨0,0,0,0⟩) →
    est' = (contract u flag false (e.ram a.draws) model).estimated →
    HeaderMatches {model with H := readOutput finish.machine, estimated := est'} (e.actual stop) ∧
      (e.actual stop).stopped = false ∧ (e.actual stop).pending = [] ∧
      (e.actual stop).refreshes = a.r.refreshes+1 ∧
      e.cur (a.draws+1+GuardedGapCollector.draws e.q e.ram (a.draws+1) len) = stop := by
  intro len selected stop htrace hadded hest
  have hl := (incident_cap v hsub u).1
  change len ≤ e.G.length at hl
  have hN : a.draws+1+len ≤ e.N := by
    have hi := ha.before_horizon horizon
    have hd := ha.draws_le_index
    dsimp only [N]; omega
  obtain ⟨hc,hpos,hend⟩ := sampled_coupled_repair_draws e.K e.n e.m e.T e.N clock steps a.draws len
    e.η e.q e.G e.S e.raw start v.qpos v.qsmall v.rawUnit hN he htrace
  change e.ram a.draws = e.raw (e.cur a.draws) at hc
  rw [ha.cursor] at hc
  have hq : 1-e.q=e.p := by dsimp only [q]; ring
  change selected = (List.range' 0 len).filter (fun j => decide (e.raw (e.cur a.draws+1+j)<1-e.q)) at hpos
  rw [ha.cursor,hq] at hpos
  have hs := matched_repair_boundary e.K e.m e.n e.T a.index e.η e.G e.strategy e.raw src model u flag
    a.s.machine finish.machine a.H new rem added selected a.halves halves' a.weights w' est'
    srcOk hactive hsel ha.inv.inv hnew (ha.inv.ro_eq.trans hH) hperm hrem hadded
    (hc ▸ hest) ha.inv.weights hw (by simpa only [←srcOk.live] using hpos)
  rw [←srcOk.live] at hs
  obtain ⟨hm,hstop,hpend,hr⟩ := hs
  refine ⟨hm,hstop,hpend,hr.trans (congrArg (·+1) hrefresh),?_⟩
  change e.cur _ = e.cur a.draws+1+len at hend
  rw [ha.cursor] at hend
  exact hend

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

set_option maxHeartbeats 3000000 in
theorem solution : (type_of% (@AdaptiveRefresh.Main.RAMImplementation.CoupledInput.align_repair)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.onlineDeletion_full)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.sampledInsertKernel_correct)) :=
  ⟨@AdaptiveRefresh.Main.RAMImplementation.CoupledInput.align_repair,
    @AdaptiveRefresh.Main.RAMImplementation.onlineDeletion_full,
    @AdaptiveRefresh.Main.RAMImplementation.sampledInsertKernel_correct⟩


