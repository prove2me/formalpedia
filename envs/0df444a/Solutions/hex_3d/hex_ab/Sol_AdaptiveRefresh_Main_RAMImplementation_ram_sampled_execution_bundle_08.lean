-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_08
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T23:56:22.585438+00:00
-- url     : https://prove2.me/submissions/3e96dee7-eab8-4686-b152-dee07214ff07

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

import Theorems.hex_d1.hex_c5.Thm_AdaptiveRefresh_Main_RAMImplementation_OnlinePlacement_iterate_of_running

import Theorems.hex_0f.hex_27.Thm_AdaptiveRefresh_Main_RAMImplementation_incidentForestMask_leafOrder

import Theorems.hex_5c.hex_86.Thm_AdaptiveRefresh_Main_RAMImplementation_packed_sampled_degree

import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate

import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate

import Theorems.hex_fe.hex_cc.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_03

import Theorems.hex_2f.hex_11.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_04

import Theorems.hex_54.hex_15.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_05

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

private theorem AdaptiveRefresh.Main.RAMImplementation.counterHeapInitCode_correct : type_of% (@And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03))) := @And.left _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03))

private theorem AdaptiveRefresh.Main.RAMImplementation.degreeLeaves_loop : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03)))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03)))

private theorem AdaptiveRefresh.Main.RAMImplementation.forestBuildArith_correct : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04)))))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04)))))

private theorem AdaptiveRefresh.Main.RAMImplementation.heapBottomUpCode_correct : type_of% (@And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03)))))) := @And.left _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03)))))

private theorem AdaptiveRefresh.Main.RAMImplementation.indexedScanFront_correct : type_of% (@And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05)) := @And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05)

private theorem AdaptiveRefresh.Main.RAMImplementation.sampledGraphInv_congr_below : type_of% (@And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))))) := @And.right _ _ (@And.right _ _ (@And.right _ _ (@And.right _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05))))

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

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapUpdatePath_le {node x : ℕ} (hx : x ∈ heapUpdatePath node) : x ≤ node := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    rw [heapUpdatePath] at hx
    split at hx
    · simp at hx
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact le_rfl
      · exact (ih (n/2) (by omega) ht).trans (by omega)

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

end AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem canonicalSampledBases_disjoint (n m : ℕ) :
    DisjointSampledBases (canonicalSampledBases n m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [canonicalSampledBases] <;> omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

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

private theorem forestPrepOnline_correct (n m bk T : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 0) (hh : s.machine.halted = false) (hd : s.done = false)
    (hz : s.machine.nr 0 = 0) (hm : s.machine.nr 111 = m) :
    ∃ k ≤ 4, let t := (onlineStep forestPrepOnline n m bk T η G dec S ω)^[k] s
    t.machine.pc = 4 ∧ t.machine.halted = false ∧ t.done = false ∧ t.work = s.work + k ∧
      t.history = s.history ∧ t.G = s.G ∧ t.outputs = s.outputs ∧ t.message = s.message ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      t.machine.nr 15 = max 2 m ∧ t.machine.rr 45 = η ∧
      (∀ r, r ≠ 15 → t.machine.nr r = s.machine.nr r) ∧
      (∀ r, r ≠ 45 → t.machine.rr r = s.machine.rr r) := by
  by_cases h2m : 2 ≤ m
  · refine ⟨4, by omega, ?_⟩
    have hstep : (onlineStep forestPrepOnline n m bk T η G dec S ω)^[4] s =
        {s with
          machine := {s.machine with
            pc := 4
            nr := Function.update (Function.update s.machine.nr 15 2) 15 m
            rr := Function.update s.machine.rr 45 η}
          work := s.work + 4} := by
      simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, forestPrepOnline,
        initialRealInput, hp, hh, hd, hz, hm, h2m]
    rw [hstep]
    refine ⟨rfl, hh, hd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [max_eq_right h2m], by simp, ?_, ?_⟩
    · intro r h15; simp [Function.update_of_ne h15]
    · intro r h45; simp [Function.update_of_ne h45]
  · have hlt : m < 2 := by omega
    refine ⟨3, by omega, ?_⟩
    have hstep : (onlineStep forestPrepOnline n m bk T η G dec S ω)^[3] s =
        {s with
          machine := {s.machine with
            pc := 4
            nr := Function.update s.machine.nr 15 2
            rr := Function.update s.machine.rr 45 η}
          work := s.work + 3} := by
      simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, forestPrepOnline,
        initialRealInput, hp, hh, hd, hz, hm, h2m]
    rw [hstep]
    refine ⟨rfl, hh, hd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [max_eq_left hlt.le], by simp, ?_, ?_⟩
    · intro r h15; simp [Function.update_of_ne h15]
    · intro r h45; simp [Function.update_of_ne h45]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem forestInitFront_correct (K n m T : ℕ) (η : ℝ) (G : Graph) (S S' : Strategy)
    (ω : ℕ → ℝ) (tail : OnlineProgram) (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1) :
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let b := canonicalSampledBases n m
    let H := (List.range G.length).filter (fun i => decide (ω i < p))
    let d := (max 2 m).log2 + 1
    let stride := 2 * 2^d
    let Δ := initialMaxDegree n G
    ∃ k ≤ (61 + 106 * G.length + (12 * n + 15 * G.length + 8 +
        (6 * ((max 2 m).log2 + 1) + ((max 2 m).log2 + 1) * (5 * (max 2 m).log2 + 10) + 32))) +
        4 + ((6 * d + 22) + (6 * n + 10) + (7 * 2^d + 5) + (8 * G.length + 2) +
          ((24 * (d + 1) + 24) * G.length + 3)),
      ∃ halves w, let s := interaction (forestInitFront K tail) n m 0 T η G true S ω k
      let table := s.machine.nr 151
      let leaf := table + n
      let dense := leaf + stride
      let links := dense + m
      let arena := links + stride
      s.machine.pc = 409 ∧ s.machine.halted = false ∧ s.done = false ∧ s.work = k ∧
      s.history = ([], [], (List.range G.length).map ω) ∧ s.G = G ∧ s.outputs = [] ∧
      s.message = ([], []) ∧ SampledGraphInv b G H halves w s.machine.nm s.machine.rm ∧
      (∀ j ∈ H, w j = p⁻¹) ∧ SampledBaseRegs b s.machine.nr ∧
      readOutput s.machine = (budgetRefreshRun K m n G η T false S' ω G.length).H ∧
      s.machine.nr 119 = b.halfEdgeIdxBase + 2 * m + n + 1 ∧ s.machine.nr 119 ≤ table ∧
      (∀ j (hj : j < G.length), s.machine.nm (s.machine.nr 119 + G[j].id) = j + 1 ∧ s.machine.nr 119 + G[j].id < table) ∧
      s.machine.nr 0 = 0 ∧ s.machine.nr 100 = n ∧ s.machine.nr 111 = m ∧ s.machine.nr 112 = G.length ∧
      s.machine.nr 113 = 2^d ∧ s.machine.nr 114 = d ∧ s.machine.nr 117 = leaf ∧ s.machine.nr 118 = links ∧
      s.machine.nr 120 = table ∧ s.machine.nr 121 = dense ∧ s.machine.nr 122 = dense ∧
      s.machine.nr 133 = 1 ∧ s.machine.nr 134 = stride ∧ s.machine.nr 153 = arena ∧
      s.machine.nr 156 = arena + n * stride ∧
      s.machine.rr 20 = p⁻¹ ∧ s.machine.rr 45 = η ∧ s.machine.rr 131 = p ∧
      s.machine.rr 140 = 8 * Δ ∧ s.machine.rr 141 = η * Δ / 2 ∧
      (∀ j < n, s.machine.nm (table + j) = vertexTreeBase arena d j) ∧
      (∀ x < 2^d * 2, s.machine.nm (links + x) = x / 2) ∧
      (∀ j < G.length, s.machine.nm (leaf + (2^d + j)) = j ∧ s.machine.nm (dense + j) = 2^d + j) ∧
      IncidentForestInv n arena d (incidentForestMask G d (fun j => decide (j < G.length))) s.machine.nm s.machine.rm ∧
      ∀ j, arena + n * stride ≤ j → s.machine.rm j = 0 := by
  dsimp only
  let P := forestInitFront K tail
  let H := (List.range G.length).filter (fun i => decide (ω i < budgetSamplingRate K m η (initialMaxDegree n G)))
  let before294 := indexedScanFront K []
  have len294 : before294.length = 294 := rfl
  have layout : before294 ++ (forestInitPrefix K).map (OnlinePlacement.relocateOnline 294) ++ tail = P := by
    simp only [P, forestInitFront, forestInitTail, indexedScanFront, sampledScanFront, before294,
      List.append_assoc, List.append_nil]
  obtain ⟨k0, hk0, halves, w, h0⟩ := indexedScanFront_correct K n m T η G S S' ω (forestInitTail K tail)
    hg hm hw hη hdense hnp
  let s0 := interaction P n m 0 T η G true S ω k0
  change s0.machine.pc = 294 ∧ _ at h0
  obtain ⟨pc0, hr0, hd0, wk0, hist0, live0, outs0, msg0, inv0, w0, bases0, ro0,
    n119_0, le151_0, dir0, n0_0, n100_0, n111_0, n112_0, r20_0, r131_0, rm0⟩ := h0
  have wk0' : s0.work = k0 := wk0
  have inv0' : SampledGraphInv (canonicalSampledBases n m) G H halves w s0.machine.nm s0.machine.rm := inv0
  have le151_0' : s0.machine.nr 119 ≤ s0.machine.nr 151 := le151_0
  have n119_0' : s0.machine.nr 119 = (canonicalSampledBases n m).halfEdgeIdxBase + 2 * m + n + 1 := n119_0
  have rm0' : ∀ j, m ≤ j → s0.machine.rm j = 0 := rm0
  let s0' := {s0 with machine := {s0.machine with pc := 0}}
  have hs0' : {s0' with machine := arithmeticAt 294 s0'.machine} = s0 := by
    simp [s0', arithmeticAt, ← pc0]
  -- Step 1 inside forestInitPrefix K: run forestPrepOnline (≤ 4 steps)
  let Q := forestInitPrefix K
  have hpreplen : forestPrepOnline.length = 4 := rfl
  have q_lay1 : [] ++ forestPrepOnline.map (OnlinePlacement.relocateOnline 0) ++
      (forestBuildArith K).map (OnlineInstruction.core ∘ relocateArithmetic 4) = Q := by
    have rel0 : forestPrepOnline.map (OnlinePlacement.relocateOnline 0) = forestPrepOnline := rfl
    simp only [Q, forestInitPrefix, placedOnlineBlock, hpreplen, rel0,
      List.nil_append, List.append_nil]
  obtain ⟨k1, hk1, pc1, hr1, hd1, wk1, hist1, live1, outs1, msg1, nm1, rm1, n15_1, r45_1, nr1, rr1⟩ :=
    forestPrepOnline_correct n m 0 T η G true S ω s0' rfl hr0 hd0 n0_0 n111_0
  let s1 := (onlineStep forestPrepOnline n m 0 T η G true S ω)^[k1] s0'
  have pl_q1 := OnlinePlacement.iterate_of_running [] forestPrepOnline
    ((forestBuildArith K).map (OnlineInstruction.core ∘ relocateArithmetic 4)) n m 0 T k1 η G true S ω s0' hr1
  rw [List.length_nil, q_lay1] at pl_q1
  have run_q1 : (onlineStep Q n m 0 T η G true S ω)^[k1] s0' = s1 := by
    simpa [arithmeticAt] using pl_q1
  -- Step 2 inside forestInitPrefix K: run forestBuildArith K
  let a1 := {s1.machine with pc := 0}
  have bases1 : SampledBaseRegs (canonicalSampledBases n m) s1.machine.nr := by
    rcases bases0 with ⟨a, c, d, e, f, g, i, j, k, l⟩
    constructor <;> rw [nr1 _ (by decide)] <;> assumption
  have a1_151 : a1.nr 151 = s0.machine.nr 151 := nr1 151 (by decide)
  have build := forestBuildArith_correct K n m G H halves w η a1 hK hg hm hw hη hdense hnp rfl hr1
    ((nr1 0 (by decide)).trans n0_0) n15_1
    ((nr1 100 (by decide)).trans n100_0) bases1.hedgeU bases1.hedgeV
    ((nr1 111 (by decide)).trans n111_0)
    ((nr1 112 (by decide)).trans n112_0)
    (a1_151.symm ▸ (n119_0' ▸ le151_0'))
    r45_1 ((rr1 20 (by decide)).trans r20_0)
    (by rw [show a1.nm = s0.machine.nm from nm1, show a1.rm = s0.machine.rm from rm1]; exact inv0')
    (fun j hj => by rw [show a1.rm = s0.machine.rm from rm1]; exact rm0' j hj)
  obtain ⟨k2, hk2, pc2, hr2, n0_2, n100_2, n111_2, n112_2, n113_2, n114_2, n117_2, n118_2,
    n120_2, n121_2, n122_2, n133_2, n134_2, n151_2, n153_2, n156_2, nr2, r20_2, r45_2, r140_2, r141_2, rr2,
    ptrs2, parents2, leaves2, inv2, nm2, rm2⟩ := build
  rw [a1_151] at n117_2 n118_2 n120_2 n121_2 n122_2 n153_2 n156_2 ptrs2 parents2 leaves2 inv2 nm2 rm2
  let a2 := (arithmeticStep (forestBuildArith K))^[k2] a1
  have pl_q2 := placed_online_iterate forestPrepOnline [] (forestBuildArith K)
    n m 0 T k2 η G true S ω s1 a1 hd1 hr2
  have q_lay2 : placedOnlineBlock forestPrepOnline (forestBuildArith K) [] = Q := rfl
  have prep_len : forestPrepOnline.length = 4 := rfl
  have start_q2 : {s1 with machine := arithmeticAt 4 a1} = s1 := by
    refine congrArg (fun m => {s1 with machine := m}) ?_
    show arithmeticAt 4 {s1.machine with pc := 0} = s1.machine
    have hpc1' : s1.machine.pc = 4 := pc1
    rcases hm : s1.machine with ⟨mpc, mnr, mrr, mnm, mrm, mhh⟩
    rw [hm] at hpc1'
    simp only [arithmeticAt]
    simp only [ArithmeticState.mk.injEq] at *
    have hpc : mpc = 4 := hpc1'
    exact ⟨hpc.symm, trivial, trivial, trivial, trivial, trivial⟩
  rw [q_lay2, prep_len, start_q2] at pl_q2
  let s2 := (onlineStep Q n m 0 T η G true S ω)^[k2 + k1] s0'
  have s2_eq : s2 = {s1 with machine := arithmeticAt 4 a2, work := s1.work + k2} := by
    change (onlineStep Q n m 0 T η G true S ω)^[k2 + k1] s0' = _
    rw [Function.iterate_add_apply, run_q1]
    exact pl_q2
  have hr_s2 : s2.machine.halted = false := by rw [s2_eq]; exact hr2
  -- Step 3: lift from Q to P
  have pl_p := OnlinePlacement.iterate_of_running before294 Q tail n m 0 T (k2 + k1) η G true S ω s0' hr_s2
  rw [len294, layout, hs0'] at pl_p
  refine ⟨(k2 + k1) + k0, by omega, halves, w, ?_⟩
  have hfinal : interaction P n m 0 T η G true S ω ((k2 + k1) + k0) =
      {s2 with machine := arithmeticAt 294 s2.machine} := by
    change (onlineStep P n m 0 T η G true S ω)^[(k2 + k1) + k0] _ = _
    rw [Function.iterate_add_apply]
    exact pl_p
  rw [hfinal, s2_eq]
  have table_eq : a2.nr 151 = s0.machine.nr 151 :=
    n151_2.trans (nr1 151 (by decide))
  have nr_pres_Q (r : ℕ) (h14 : r ≠ 14) (h16 : r ≠ 16) (h17 : r ≠ 17) (h18 : r ≠ 18) (h19 : r ≠ 19)
      (h70 : r < 70 ∨ 79 < r) (h113 : r ≠ 113) (h114 : r ≠ 114) (h117 : r ≠ 117) (h118 : r ≠ 118)
      (h120 : r ≠ 120) (h121 : r ≠ 121) (h122 : r ≠ 122) (h133 : r ≠ 133) (h134 : r ≠ 134)
      (h150 : r ≠ 150) (h153 : r ≠ 153) (h154 : r ≠ 154) (h155 : r ≠ 155) (h156 : r ≠ 156) (h157 : r ≠ 157)
      (h15 : r ≠ 15) :
      a2.nr r = s0.machine.nr r :=
    (nr2 r h14 h16 h17 h18 h19 h70 h113 h114 h117 h118 h120 h121 h122 h133 h134 h150 h153 h154 h155 h156 h157).trans
      (nr1 r h15)
  have inv_final : SampledGraphInv (canonicalSampledBases n m) G H halves w a2.nm a2.rm := by
    have hdisj := canonicalSampledBases_disjoint n m
    apply sampledGraphInv_congr_below hdisj inv0'
    · intro addr ha
      have hlt : addr < s0.machine.nr 151 := by
        have : (canonicalSampledBases n m).halfEdgeIdxBase + (2 * m + 1) ≤ s0.machine.nr 151 := by omega
        exact ha.trans_le this
      exact (nm2 addr (Or.inl hlt)).trans (congrFun nm1 addr)
    · intro addr ha
      have harena : addr < s0.machine.nr 151 + n + 2 * 2^((max 2 m).log2 + 1) + m + 2 * 2^((max 2 m).log2 + 1) := by
        dsimp only [canonicalSampledBases] at ha n119_0'
        omega
      exact (rm2 addr (Or.inl harena)).trans (congrFun rm1 addr)
  have bases_final : SampledBaseRegs (canonicalSampledBases n m) a2.nr := by
    rcases bases0 with ⟨a, c, d, e, f, g, i, j, k, l⟩
    constructor <;> rw [nr_pres_Q _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] <;> assumption
  have ro_eq : readOutput (arithmeticAt 294 (arithmeticAt 4 a2)) = readOutput s0.machine := by
    have hinv_ro := sampledGraph_readOutput inv0'
    have hinv_ro2 := sampledGraph_readOutput inv_final
    simpa [readOutput, arithmeticAt] using hinv_ro2.trans hinv_ro.symm
  have n119_eq : a2.nr 119 = s0.machine.nr 119 :=
    nr_pres_Q 119 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [arithmeticAt]
  rw [table_eq]
  refine ⟨by change 294 + (4 + a2.pc) = 409; rw [pc2], hr2, hd1, ?_,
    hist1.trans hist0, live1.trans live0, outs1.trans outs0, msg1.trans msg0,
    inv_final, w0, bases_final, ro_eq.trans ro0, n119_eq.trans n119_0', n119_eq.symm ▸ le151_0', ?_,
    n0_2, n100_2, n111_2, n112_2, n113_2, n114_2, n117_2, n118_2, n120_2, n121_2, n122_2,
    n133_2, n134_2, n153_2, n156_2, r20_2, r45_2, ?_, r140_2, r141_2,
    ptrs2, parents2, leaves2, inv2, ?_⟩
  · change s1.work + k2 = k2 + k1 + k0; rw [wk1, wk0']; omega
  · intro j hj
    rw [nr_pres_Q 119 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hdirj : s0.machine.nm (s0.machine.nr 119 + G[j].id) = j + 1 ∧
        s0.machine.nr 119 + G[j].id < s0.machine.nr 151 := dir0 j hj
    exact ⟨(nm2 _ (Or.inl hdirj.2)).trans (congrFun nm1 _ |>.trans hdirj.1), hdirj.2⟩
  · exact (rr2 131 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((rr1 131 (by decide)).trans r131_0)
  · intro j hj
    exact (rm2 j (Or.inr hj)).trans (by
      rw [congrFun rm1 j]
      exact rm0' j (by dsimp only [canonicalSampledBases] at n119_0'; omega))

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapAddrCode_correct (s : ArithmeticState) (arenaBase stride m : ℕ)
    (hp : s.pc = 0) (hh : s.halted = false) (hz : s.nr 0 = 0) (h1 : s.nr 133 = 1)
    (hm : s.nr 111 = m) (hs : s.nr 134 = stride) (ha : s.nr 156 = arenaBase) :
    let counterHeapBase := arenaBase
    let degreeHeapBase := counterHeapBase + stride
    let worklistBase := degreeHeapBase + stride
    let posStart := worklistBase + (2 * m + 2)
    let gapScratchBase := posStart + (m + 2)
    let t := (arithmeticStep heapAddrCode)^[12] s
    t.pc = 12 ∧ t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nr 135 = counterHeapBase ∧ t.nr 136 = degreeHeapBase ∧
      t.nr 137 = worklistBase ∧ t.nr 138 = posStart ∧ t.nr 139 = gapScratchBase ∧
      t.nr 140 = counterHeapBase + 1 ∧ t.nr 141 = degreeHeapBase + 1 ∧
      ∀ r, (r < 135 ∨ 141 < r) → t.nr r = s.nr r := by
  dsimp only
  have hrun : (arithmeticStep heapAddrCode)^[12] s =
      {s with
        pc := 12
        nr := Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update s.nr
            135 arenaBase) 140 (arenaBase + 1)) 136 (arenaBase + stride))
          141 (arenaBase + stride + 1)) 137 (arenaBase + stride + stride))
          138 (arenaBase + stride + stride + m + m + 1 + 1))
          139 (arenaBase + stride + stride + m + m + 1 + 1 + m + 1 + 1)} := by
    simp [Function.iterate_succ_apply', arithmeticStep, heapAddrCode, hp, hh, hz, h1, hm, hs, ha]
  rw [hrun]
  refine ⟨rfl, hh, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]; try omega
  · simp [Function.update_apply]; try omega
  · simp [Function.update_apply]; try omega
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro r hr
    simp [Function.update_apply]
    split_ifs <;> omega

private theorem degreeHeapInitCode_correct (s : ArithmeticState) (base width n d degHBase table : ℕ)
    (invWeight thresh : ℝ) (degH degG : Fin n → ℝ)
    (hwpos : 0 < width) (hle : n ≤ width) (hp : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h100 : s.nr 100 = n) (h103 : s.nr 103 = degHBase)
    (h113 : s.nr 113 = width) (h114 : s.nr 114 = d) (h120 : s.nr 120 = table)
    (h133 : s.nr 133 = 1) (h136 : s.nr 136 = base)
    (h20 : s.rr 20 = invWeight) (h141 : s.rr 141 = thresh)
    (hsepDeg : ∀ v : Fin n, degHBase + v.val < base)
    (hsepTab : ∀ v : Fin n, table + v.val < base ∧ s.nm (table + v.val) + 1 < base)
    (hcount : ∀ v : Fin n, s.nm (degHBase + v.val) < 2 ^ (d + 1) ∧
      (s.nm (degHBase + v.val) : ℝ) * invWeight = degH v)
    (hdegG : ∀ v : Fin n, s.rm (s.nm (table + v.val) + 1) = degG v) :
    ∃ k ≤ (25 + (d + 1) * (5 * d + 10)) * width + 14 * (width - 1) + 12,
      let t := (arithmeticStep degreeHeapInitCode)^[k] s
      let score : Fin n → ℝ := fun v => if thresh < |degH v - degG v| then 1 else 0
      t.pc = 73 ∧ t.halted = false ∧ MaxHeapInv n width base score t.nm t.rm ∧
      (∀ r, (r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) → r ≠ 14 → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 61 → r ≠ 62 → r ≠ 63 → r ≠ 64 → r ≠ 65 → r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
      ∀ addr, addr < base ∨ base + 2 * width ≤ addr →
        t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr := by
  let score : Fin n → ℝ := fun v => if thresh < |degH v - degG v| then 1 else 0
  let a := {s with
    pc := 6
    nr := Function.update (Function.update s.nr 13 d) 21 0
    rr := Function.update (Function.update s.rr 60 0) 65 (-1)
    nm := Function.update s.nm base 0
    rm := Function.update s.rm base 0}
  have hpre : (arithmeticStep degreeLeavesCode)^[6] s = a := by
    have f0 : degreeLeavesCode[0]? = some (.natStore 136 0) := rfl
    have f1 : degreeLeavesCode[1]? = some (.realConst 60 0) := rfl
    have f2 : degreeLeavesCode[2]? = some (.realStore 136 60) := rfl
    have f3 : degreeLeavesCode[3]? = some (.realConst 65 (-1)) := rfl
    have f4 : degreeLeavesCode[4]? = some (.natAdd 13 114 0) := rfl
    have f5 : degreeLeavesCode[5]? = some (.natConst 21 0) := rfl
    simp [Function.iterate_succ_apply', arithmeticStep, f0, f1, f2, f3, f4, f5,
      hp, hh, h136, h0, h114, a]
  have hne_base (x : ℕ) (hx : x < base) : x ≠ base := by omega
  obtain ⟨k1, hk1, pc1, hr1, nr1, rr1, leaves1, frame1⟩ :=
    degreeLeaves_loop a base width n d degHBase table 0 width invWeight thresh degH degG
      (by omega) hle rfl hh
      (by simp [a, h0]) (by simp [a]) (by simp [a, h100]) (by simp [a, h103])
      (by simp [a, h113]) (by simp [a, h120]) (by simp [a, h133]) (by simp [a, h136])
      (by simp [a]) (by simp [a, h20]) (by simp [a]) (by simp [a, h141])
      hsepDeg
      (fun v => ⟨(hsepTab v).1, by simp [a, Function.update_of_ne (hne_base _ (hsepTab v).1)]; exact (hsepTab v).2⟩)
      (fun v => by simp [a, Function.update_of_ne (hne_base _ (hsepDeg v))]; exact hcount v)
      (fun v => by
        simp [a, Function.update_of_ne (hne_base _ (hsepTab v).1),
          Function.update_of_ne (hne_base _ (hsepTab v).2)]
        exact hdegG v)
  let s1 := (arithmeticStep degreeLeavesCode)^[k1] a
  have run1 : (arithmeticStep degreeHeapInitCode)^[k1 + 6] s = s1 := by
    have lay : placedArithBlock ([] : List ArithmeticInstruction) degreeLeavesCode
        ([.natAdd 86 136 0, .natSub 85 113 133] ++ heapBottomUpCode.map (relocateArithmetic 53)) =
        degreeHeapInitCode := rfl
    have hmap : degreeLeavesCode.map (relocateArithmetic 0) = degreeLeavesCode := rfl
    have pl := placed_arith_iterate [] degreeLeavesCode
      ([.natAdd 86 136 0, .natSub 85 113 133] ++ heapBottomUpCode.map (relocateArithmetic 53))
      (k1 + 6) s (by rw [Function.iterate_add_apply, hpre]; exact hr1)
    rw [lay] at pl
    simpa [arithmeticAt, hmap, s1, Function.iterate_add_apply, hpre] using pl
  let s2 := {s1 with
    pc := 53
    nr := Function.update (Function.update s1.nr 86 base) 85 (width - 1)}
  have run2 : (arithmeticStep degreeHeapInitCode)^[2] s1 = s2 := by
    have h136_1 : s1.nr 136 = base := (nr1 136 (Or.inr (by decide))).trans (by simp [a, h136])
    have h0_1 : s1.nr 0 = 0 := (nr1 0 (Or.inl (by decide))).trans (by simp [a, h0])
    have h113_1 : s1.nr 113 = width := (nr1 113 (Or.inr (by decide))).trans (by simp [a, h113])
    have h133_1 : s1.nr 133 = 1 := (nr1 133 (Or.inr (by decide))).trans (by simp [a, h133])
    have f51 : degreeHeapInitCode[51]? = some (.natAdd 86 136 0) := rfl
    have f52 : degreeHeapInitCode[52]? = some (.natSub 85 113 133) := rfl
    have hpc1 : s1.pc = 51 := pc1
    have hhr1 : s1.halted = false := hr1
    simp [Function.iterate_succ_apply', arithmeticStep, hpc1, hhr1, f51, f52, h136_1, h0_1,
      h113_1, h133_1, s2]
  let b3 := {s2 with pc := 0}
  have h0node : b3.rm (base + 0) = 0 ∧ b3.nm (base + 0) = 0 := by
    have hf := frame1 (base + 0) (Or.inl (by omega))
    change s1.rm (base + 0) = 0 ∧ s1.nm (base + 0) = 0
    rw [hf.1, hf.2]; simp [a]
  have hbu := heapBottomUpCode_correct b3 base width score hwpos rfl hr1
    (by simp [b3, s2]) (by simp [b3, s2])
    (fun v hv => by
      have hl := leaves1 v (Nat.zero_le _) hv
      simpa [b3, s2, score] using hl)
    h0node
  let s3 := (arithmeticStep heapBottomUpCode)^[14 * (width - 1) + 3] b3
  have run3 : (arithmeticStep degreeHeapInitCode)^[14 * (width - 1) + 3] s2 = arithmeticAt 53 s3 := by
    have lay : placedArithBlock (degreeLeavesCode ++ [.natAdd 86 136 0, .natSub 85 113 133])
        heapBottomUpCode [] = degreeHeapInitCode := by
      dsimp only [placedArithBlock]
      rw [show (degreeLeavesCode ++ [ArithmeticInstruction.natAdd 86 136 0,
        ArithmeticInstruction.natSub 85 113 133]).length = 53 from rfl]
      simp [degreeHeapInitCode, List.append_assoc]
    have hlen : (degreeLeavesCode ++ [ArithmeticInstruction.natAdd 86 136 0,
      ArithmeticInstruction.natSub 85 113 133]).length = 53 := rfl
    have hstart : arithmeticAt 53 b3 = s2 := rfl
    have it := placed_arith_iterate (degreeLeavesCode ++ [ArithmeticInstruction.natAdd 86 136 0,
      ArithmeticInstruction.natSub 85 113 133])
      heapBottomUpCode [] (14 * (width - 1) + 3) b3 hbu.2.1
    rw [lay, hlen, hstart] at it
    exact it
  refine ⟨14 * (width - 1) + 3 + (2 + (k1 + 6)), by omega, ?_⟩
  dsimp only
  rw [Function.iterate_add_apply, Function.iterate_add_apply _ 2 (k1 + 6), run1, run2, run3]
  refine ⟨by change 53 + s3.pc = 73; rw [hbu.1], hbu.2.1, hbu.2.2.1, ?_, ?_, ?_⟩
  · intro r hr _
    have h15 : r < 15 ∨ 23 ≤ r := by omega
    have h80 : r < 80 ∨ 89 < r := by omega
    have e3 := hbu.2.2.2.1 r h80
    have e2 : b3.nr r = s1.nr r := by
      simp [b3, s2, Function.update_of_ne (by omega : r ≠ 85), Function.update_of_ne (by omega : r ≠ 86)]
    exact e3.trans (e2.trans ((nr1 r h15).trans (by simp [a, show r ≠ 13 by omega, show r ≠ 21 by omega])))
  · intro r h60 h61 h62 h63 h64 h65 h80 h81
    have e3 := hbu.2.2.2.2.1 r h80 h81
    have e2 : b3.rr r = s1.rr r := rfl
    exact e3.trans (e2.trans ((rr1 r h60 h61 h62 h63 h64).trans (by simp [a, h60, h65])))
  · intro addr haddr
    have hf3 : s3.nm addr = b3.nm addr ∧ s3.rm addr = b3.rm addr :=
      hbu.2.2.2.2.2 addr (by rcases haddr with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have hf1 := frame1 addr (by rcases haddr with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have hne0 : addr ≠ base := by rcases haddr with h | h <;> omega
    exact ⟨hf3.1.trans (hf1.1.trans (by simp [a, hne0])),
      hf3.2.trans (hf1.2.trans (by simp [a, hne0]))⟩

private theorem list_filter_decide_lt (l : Graph) :
    (List.range l.length).filter (fun j => decide (j < l.length)) = List.range l.length :=
  List.filter_eq_self.mpr (fun _ hj => decide_eq_true (List.mem_range.mp hj))

private theorem activeLeaves_full_degree (n d : ℕ) (G : Graph) (rm : ℕ → ℝ) (base : ℕ)
    (hg : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (hcap : G.length ≤ 2 ^ d)
    (u : Fin n) (hvalid : ValidActiveTree rm base (incidentForestMask G d (fun j => decide (j < G.length)) u.val) d 1) :
    rm (base + 1) = degree n G u := by
  have hroot : rm (base + 1) =
      ((activeTreeLeaves (incidentForestMask G d (fun j => decide (j < G.length)) u.val) d 1).length : ℝ) := by
    cases hd : d with
    | zero => rw [hd] at hvalid; exact hvalid
    | succ d' => rw [hd] at hvalid; exact hvalid.1
  rw [hroot]
  have hord := incidentForestMask_leafOrder G d u.val (fun j => decide (j < G.length)) hcap
  have hlen : (activeTreeLeaves (incidentForestMask G d (fun j => decide (j < G.length)) u.val) d 1).length =
      (incident (((List.range G.length).filter (fun j => decide (j < G.length))).map
        (fun j => G.getD j ⟨0, 0, 0, 0⟩)) u.val).length := by
    simpa [List.length_map] using congrArg List.length hord
  have hgraph : ((List.range G.length).filter (fun j => decide (j < G.length))).map
      (fun j => G.getD j ⟨0, 0, 0, 0⟩) = G := by
    rw [list_filter_decide_lt]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [hlen, hgraph]
  exact (degree_eq_incident_length n G hg hw u).symm

private theorem halves_length_lt_pow {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm) (v : Fin b.n) :
    (halves v.val).length ≤ 2 * b.m := by
  have hnodup : (halves v.val).Nodup := (hinv.half_inv v.val v.isLt).nodup
  have hsub : (halves v.val).toFinset ⊆ ((List.range (2 * b.m)).map (· + 1)).toFinset := by
    intro h hh
    rw [List.mem_toFinset] at hh ⊢
    obtain ⟨j, _, hjG, hdir⟩ := (hinv.half_spec v.val v.isLt h).mp hh
    have hjm : j < b.m := hjG.trans_le hinv.gm
    have hpos : 1 ≤ h ∧ h ≤ 2 * b.m := by rcases hdir with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    exact List.mem_map.mpr ⟨h - 1, List.mem_range.mpr (by omega), by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup] at hcard
  exact hcard.trans (by simpa using List.toFinset_card_le ((List.range (2 * b.m)).map (· + 1)))

set_option maxHeartbeats 1500000 in
private theorem heapInitCode_correct (s : ArithmeticState) (n m d arena degHBase table : ℕ)
    (invWeight thresh : ℝ) (degH degG : Fin n → ℝ)
    (hle : n ≤ 2 ^ d) (hp : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h100 : s.nr 100 = n) (h103 : s.nr 103 = degHBase)
    (hmreg : s.nr 111 = m) (h113 : s.nr 113 = 2 ^ d) (h114 : s.nr 114 = d)
    (h120 : s.nr 120 = table) (h133 : s.nr 133 = 1) (h134 : s.nr 134 = 2 * 2 ^ d)
    (h156 : s.nr 156 = arena + n * (2 * 2 ^ d))
    (h20 : s.rr 20 = invWeight) (h141 : s.rr 141 = thresh)
    (hsepDeg : ∀ v : Fin n, degHBase + v.val < arena + n * (2 * 2 ^ d))
    (hsepTab : ∀ v : Fin n, table + v.val < arena + n * (2 * 2 ^ d) ∧
      s.nm (table + v.val) + 1 < arena + n * (2 * 2 ^ d))
    (hcount : ∀ v : Fin n, s.nm (degHBase + v.val) < 2 ^ (d + 1) ∧
      (s.nm (degHBase + v.val) : ℝ) * invWeight = degH v)
    (hdegG : ∀ v : Fin n, s.rm (s.nm (table + v.val) + 1) = degG v) :
    let width := 2 ^ d
    let stride := 2 * width
    let counterHeapBase := arena + n * stride
    let degreeHeapBase := counterHeapBase + stride
    let worklistBase := degreeHeapBase + stride
    let posStart := worklistBase + (2 * m + 2)
    let gapScratchBase := posStart + (m + 2)
    let scoreDeg : Fin n → ℝ := fun v => if thresh < |degH v - degG v| then 1 else 0
    ∃ k ≤ 12 + (9 * width + 14 * (width - 1) + 11) +
        ((25 + (d + 1) * (5 * d + 10)) * width + 14 * (width - 1) + 12),
      let t := (arithmeticStep heapInitCode)^[k] s
      t.pc = 123 ∧ t.halted = false ∧
      t.nr 135 = counterHeapBase ∧ t.nr 136 = degreeHeapBase ∧
      t.nr 137 = worklistBase ∧ t.nr 138 = posStart ∧ t.nr 139 = gapScratchBase ∧
      t.nr 140 = counterHeapBase + 1 ∧ t.nr 141 = degreeHeapBase + 1 ∧
      (∀ r, (r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) → r ≠ 14 →
        (r < 135 ∨ 141 < r) → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 61 → r ≠ 62 → r ≠ 63 → r ≠ 64 → r ≠ 65 → r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
      MaxHeapInv n width counterHeapBase (fun _ => (0 : ℝ)) t.nm t.rm ∧
      MaxHeapInv n width degreeHeapBase scoreDeg t.nm t.rm ∧
      ∀ addr, addr < counterHeapBase ∨ worklistBase ≤ addr →
        t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr := by
  dsimp only
  let width := 2 ^ d
  let stride := 2 * width
  let counterHeapBase := arena + n * stride
  let degreeHeapBase := counterHeapBase + stride
  let worklistBase := degreeHeapBase + stride
  let posStart := worklistBase + (2 * m + 2)
  let gapScratchBase := posStart + (m + 2)
  have hwpos : 0 < width := Nat.two_pow_pos d
  -- 1. heapAddrCode (offset 0, len 12)
  obtain ⟨pc1, hr1, nm1, rm1, rr1, r135_1, r136_1, r137_1, r138_1, r139_1, r140_1, r141_1, nr1⟩ :=
    heapAddrCode_correct s (arena + n * stride) stride m hp hh h0 h133 hmreg h134 h156
  let s1 := (arithmeticStep heapAddrCode)^[12] s
  have run1 : (arithmeticStep heapInitCode)^[12] s = s1 := by
    have lay1 : placedArithBlock ([] : List ArithmeticInstruction) heapAddrCode
        (counterHeapInitCode.map (relocateArithmetic 12) ++
          degreeHeapInitCode.map (relocateArithmetic 50)) = heapInitCode := by
      have hmap0 : heapAddrCode.map (relocateArithmetic 0) = heapAddrCode := rfl
      simp [placedArithBlock, heapInitCode, hmap0, List.append_assoc]
    have hmap : heapAddrCode.map (relocateArithmetic 0) = heapAddrCode := rfl
    have pl := placed_arith_iterate [] heapAddrCode
      (counterHeapInitCode.map (relocateArithmetic 12) ++
        degreeHeapInitCode.map (relocateArithmetic 50)) 12 s hr1
    rw [lay1] at pl
    simpa [arithmeticAt, hmap, s1] using pl
  -- 2. counterHeapInitCode (offset 12, len 38)
  let a2 := {s1 with pc := 0}
  obtain ⟨k2, hk2, pc2, hr2, heap2, nr2, rr2, frame2⟩ :=
    counterHeapInitCode_correct a2 counterHeapBase width n hwpos rfl hr1
      ((nr1 0 (Or.inl (by decide))).trans h0)
      ((nr1 133 (Or.inl (by decide))).trans h133)
      ((nr1 100 (Or.inl (by decide))).trans h100)
      ((nr1 113 (Or.inl (by decide))).trans h113)
      r135_1
  let s2 := (arithmeticStep counterHeapInitCode)^[k2] a2
  have run2 : (arithmeticStep heapInitCode)^[k2] s1 = arithmeticAt 12 s2 := by
    have lay2 : placedArithBlock heapAddrCode counterHeapInitCode
        (degreeHeapInitCode.map (relocateArithmetic 50)) = heapInitCode := rfl
    have hlen : heapAddrCode.length = 12 := rfl
    have hst : arithmeticAt 12 a2 = s1 := by
      have hsub : arithmeticAt 12 a2 = {s1 with pc := 12} := by simp [a2, arithmeticAt]
      rw [hsub, ← show s1.pc = 12 from pc1]
    have pl := placed_arith_iterate heapAddrCode counterHeapInitCode
      (degreeHeapInitCode.map (relocateArithmetic 50)) k2 a2 hr2
    rw [lay2, hlen, hst] at pl
    exact pl
  -- 3. degreeHeapInitCode (offset 50, len 73)
  let a3 := {s2 with pc := 0}
  have s2_nr_pres : ∀ r, r ≠ 21 → r ≠ 22 → (r < 80 ∨ 89 < r) → (r < 135 ∨ 141 < r) → s2.nr r = s.nr r :=
    fun r a b c d' => (nr2 r a b c).trans (nr1 r d')
  have s2_lt_counter : ∀ addr, addr < counterHeapBase → s2.nm addr = s.nm addr ∧ s2.rm addr = s.rm addr := by
    intro addr ha
    have := frame2 addr (Or.inl ha)
    change s2.nm addr = s1.nm addr ∧ s2.rm addr = s1.rm addr at this
    rw [this.1, this.2, nm1, rm1]; exact ⟨rfl, rfl⟩
  have h136_2 : s2.nr 136 = degreeHeapBase := (nr2 136 (by decide) (by decide) (by decide)).trans r136_1
  obtain ⟨k3, hk3, pc3, hr3, heap3, nr3, rr3, frame3⟩ :=
    degreeHeapInitCode_correct a3 degreeHeapBase width n d degHBase table invWeight thresh degH degG
      hwpos hle rfl hr2
      (s2_nr_pres 0 (by decide) (by decide) (by decide) (by decide) |>.trans h0)
      (s2_nr_pres 100 (by decide) (by decide) (by decide) (by decide) |>.trans h100)
      (s2_nr_pres 103 (by decide) (by decide) (by decide) (by decide) |>.trans h103)
      (s2_nr_pres 113 (by decide) (by decide) (by decide) (by decide) |>.trans h113)
      (s2_nr_pres 114 (by decide) (by decide) (by decide) (by decide) |>.trans h114)
      (s2_nr_pres 120 (by decide) (by decide) (by decide) (by decide) |>.trans h120)
      (s2_nr_pres 133 (by decide) (by decide) (by decide) (by decide) |>.trans h133)
      h136_2
      ((rr2 20 (by decide) (by decide) (by decide) (by decide)).trans (by rw [congrFun rr1 20]; exact h20))
      ((rr2 141 (by decide) (by decide) (by decide) (by decide)).trans (by rw [congrFun rr1 141]; exact h141))
      (fun v => (hsepDeg v).trans_le (by dsimp only [degreeHeapBase, counterHeapBase, stride, width]; omega))
      (fun v => ⟨(hsepTab v).1.trans_le (by dsimp only [degreeHeapBase, counterHeapBase, stride, width]; omega), by
        have hm := (s2_lt_counter (table + v.val) (hsepTab v).1).1
        change s2.nm (table + v.val) + 1 < degreeHeapBase
        rw [hm]; exact (hsepTab v).2.trans_le (by dsimp only [degreeHeapBase, counterHeapBase, stride, width]; omega)⟩)
      (fun v => by
        have hm := (s2_lt_counter (degHBase + v.val) (hsepDeg v)).1
        change s2.nm (degHBase + v.val) < 2 ^ (d + 1) ∧ (s2.nm (degHBase + v.val) : ℝ) * invWeight = degH v
        rw [hm]; exact hcount v)
      (fun v => by
        have hn := (s2_lt_counter (table + v.val) (hsepTab v).1).1
        have hr' := (s2_lt_counter (s.nm (table + v.val) + 1) (hsepTab v).2).2
        change s2.rm (s2.nm (table + v.val) + 1) = degG v
        rw [hn, hr']; exact hdegG v)
  let s3 := (arithmeticStep degreeHeapInitCode)^[k3] a3
  have run3 : (arithmeticStep heapInitCode)^[k3] (arithmeticAt 12 s2) = arithmeticAt 50 s3 := by
    let b3 := heapAddrCode ++ counterHeapInitCode.map (relocateArithmetic 12)
    have hlen : b3.length = 50 := by
      have hc : counterSummaryKernel.length = 11 := rfl
      simp [b3, heapAddrCode, counterHeapInitCode, counterLeavesCode, heapBottomUpCode, hc]
    have lay3 : placedArithBlock b3 degreeHeapInitCode [] = heapInitCode := by
      dsimp only [placedArithBlock]
      rw [hlen]
      simp [b3, heapInitCode, List.append_assoc]
    have pl := placed_arith_iterate b3 degreeHeapInitCode [] k3 a3 hr3
    rw [lay3, hlen] at pl
    have hst : arithmeticAt 50 a3 = arithmeticAt 12 s2 := by
      have hsub : arithmeticAt 50 a3 = {s2 with pc := 50} := by simp [a3, arithmeticAt]
      have hsub2 : arithmeticAt 12 s2 = {s2 with pc := 12 + s2.pc} := by simp [arithmeticAt]
      rw [hsub, hsub2, show 12 + s2.pc = 50 by change 12 + _ = 50; rw [pc2]]
    rwa [hst] at pl
  refine ⟨k3 + (k2 + 12), by dsimp only [width] at hk2 hk3; omega, ?_⟩
  have hcomp : (arithmeticStep heapInitCode)^[k3 + (k2 + 12)] s = arithmeticAt 50 s3 := by
    rw [Function.iterate_add_apply, Function.iterate_add_apply _ k2 12, run1, run2, run3]
  rw [hcomp]
  have s3_nr_pres : ∀ r, (r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) → r ≠ 14 → s3.nr r = s2.nr r :=
    fun r ha hb => nr3 r ha hb
  have s3_below_deg : ∀ addr, addr < degreeHeapBase → s3.nm addr = s2.nm addr ∧ s3.rm addr = s2.rm addr :=
    fun addr ha => frame3 addr (Or.inl ha)
  refine ⟨by change 50 + s3.pc = 123; rw [pc3], hr3,
    (s3_nr_pres 135 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans
      ((nr2 135 (by decide) (by decide) (by decide)).trans r135_1),
    (s3_nr_pres 136 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h136_2,
    (s3_nr_pres 137 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans
      ((nr2 137 (by decide) (by decide) (by decide)).trans r137_1),
    (s3_nr_pres 138 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans
      ((nr2 138 (by decide) (by decide) (by decide)).trans r138_1),
    (s3_nr_pres 139 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans
      ((nr2 139 (by decide) (by decide) (by decide)).trans r139_1),
    (s3_nr_pres 140 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans
      ((nr2 140 (by decide) (by decide) (by decide)).trans r140_1),
    (s3_nr_pres 141 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans
      ((nr2 141 (by decide) (by decide) (by decide)).trans r141_1),
    fun r ha hb hc => (s3_nr_pres r ha hb).trans (s2_nr_pres r (by omega) (by omega) (by omega) hc),
    fun r h60 h61 h62 h63 h64 h65 h80 h81 =>
      (rr3 r h60 h61 h62 h63 h64 h65 h80 h81).trans
        ((rr2 r h60 h61 h80 h81).trans (by rw [congrFun rr1 r])),
    ?_, heap3, ?_⟩
  · intro j hj
    have hlt : counterHeapBase + j < degreeHeapBase := by dsimp [degreeHeapBase, stride]; omega
    have hf := s3_below_deg (counterHeapBase + j) hlt
    change s3.rm (counterHeapBase + j) = _ ∧ s3.nm (counterHeapBase + j) = _
    rw [hf.1, hf.2]
    exact heap2 j hj
  · intro addr haddr
    rcases haddr with ha | ha
    · have hf := s3_below_deg addr (ha.trans (by dsimp only [degreeHeapBase, counterHeapBase, stride, width]; omega))
      change s3.nm addr = s.nm addr ∧ s3.rm addr = s.rm addr
      rw [hf.1, hf.2]
      exact s2_lt_counter addr ha
    · have ha1 : degreeHeapBase + 2 * width ≤ addr := by
        try dsimp only [worklistBase, degreeHeapBase, counterHeapBase, stride, width] at ha ⊢
        omega
      have ha2 : counterHeapBase + 2 * width ≤ addr := by
        try dsimp only [worklistBase, degreeHeapBase, counterHeapBase, stride, width] at ha ⊢
        omega
      have f3 := frame3 addr (Or.inr ha1)
      have f2 := frame2 addr (Or.inr ha2)
      change s3.nm addr = s.nm addr ∧ s3.rm addr = s.rm addr
      rw [f3.1, f3.2, f2.1, f2.2, nm1, rm1]; exact ⟨rfl, rfl⟩

private theorem validActiveTree_congr_below {rm rm' : ℕ → ℝ} {base : ℕ} {alive : ℕ → Bool}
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem heapInitFront_correct (K n m T : ℕ) (η : ℝ) (G : Graph) (S S' : Strategy)
    (ω : ℕ → ℝ) (tail : OnlineProgram) (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1) :
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let b := canonicalSampledBases n m
    let H := (List.range G.length).filter (fun i => decide (ω i < p))
    let d := (max 2 m).log2 + 1
    let width := 2 ^ d
    let stride := 2 * width
    let Δ := initialMaxDegree n G
    ∃ k ≤ (61 + 106 * G.length + (12 * n + 15 * G.length + 8 +
        (6 * ((max 2 m).log2 + 1) + ((max 2 m).log2 + 1) * (5 * (max 2 m).log2 + 10) + 32))) +
        4 + ((6 * d + 22) + (6 * n + 10) + (7 * width + 5) + (8 * G.length + 2) +
          ((24 * (d + 1) + 24) * G.length + 3)) +
        (12 + (9 * width + 14 * (width - 1) + 11) +
          ((25 + (d + 1) * (5 * d + 10)) * width + 14 * (width - 1) + 12)),
      ∃ halves w, let s := interaction (heapInitFront K tail) n m 0 T η G true S ω k
      let ref := budgetRefreshRun K m n G η T false S' ω G.length
      let table := s.machine.nr 151
      let leaf := table + n
      let dense := leaf + stride
      let links := dense + m
      let arena := links + stride
      let counterHeapBase := arena + n * stride
      let degreeHeapBase := counterHeapBase + stride
      let worklistBase := degreeHeapBase + stride
      let posStart := worklistBase + (2 * m + 2)
      let gapScratchBase := posStart + (m + 2)
      s.machine.pc = 532 ∧ s.machine.halted = false ∧ s.done = false ∧ s.work = k ∧
      s.history = ([], [], (List.range G.length).map ω) ∧ s.G = G ∧ s.outputs = [] ∧
      s.message = ([], []) ∧ SampledGraphInv b G H halves w s.machine.nm s.machine.rm ∧
      (∀ j ∈ H, w j = p⁻¹) ∧ SampledBaseRegs b s.machine.nr ∧
      readOutput s.machine = ref.H ∧ ref.live = G ∧
      s.machine.nr 119 = b.halfEdgeIdxBase + 2 * m + n + 1 ∧ s.machine.nr 119 ≤ table ∧
      (∀ j (hj : j < G.length), s.machine.nm (s.machine.nr 119 + G[j].id) = j + 1 ∧ s.machine.nr 119 + G[j].id < table) ∧
      s.machine.nr 0 = 0 ∧ s.machine.nr 100 = n ∧ s.machine.nr 111 = m ∧ s.machine.nr 112 = G.length ∧
      s.machine.nr 113 = width ∧ s.machine.nr 114 = d ∧ s.machine.nr 117 = leaf ∧ s.machine.nr 118 = links ∧
      s.machine.nr 120 = table ∧ s.machine.nr 121 = dense ∧ s.machine.nr 122 = dense ∧
      s.machine.nr 133 = 1 ∧ s.machine.nr 134 = stride ∧
      s.machine.nr 135 = counterHeapBase ∧ s.machine.nr 136 = degreeHeapBase ∧
      s.machine.nr 137 = worklistBase ∧ s.machine.nr 138 = posStart ∧ s.machine.nr 139 = gapScratchBase ∧
      s.machine.nr 140 = counterHeapBase + 1 ∧ s.machine.nr 141 = degreeHeapBase + 1 ∧
      s.machine.nr 153 = arena ∧ s.machine.nr 156 = counterHeapBase ∧
      s.machine.rr 20 = p⁻¹ ∧ s.machine.rr 45 = η ∧ s.machine.rr 131 = p ∧
      s.machine.rr 140 = 8 * Δ ∧ s.machine.rr 141 = η * Δ / 2 ∧
      (∀ j < n, s.machine.nm (table + j) = vertexTreeBase arena d j) ∧
      (∀ x < width * 2, s.machine.nm (links + x) = x / 2) ∧
      (∀ j < G.length, s.machine.nm (leaf + (width + j)) = j ∧ s.machine.nm (dense + j) = width + j) ∧
      IncidentForestInv n arena d (incidentForestMask G d (fun j => decide (j < G.length))) s.machine.nm s.machine.rm ∧
      MaxHeapInv n width counterHeapBase (fun _ => (0 : ℝ)) s.machine.nm s.machine.rm ∧
      MaxHeapInv n width degreeHeapBase (degreeViolationScore ref η Δ) s.machine.nm s.machine.rm ∧
      ∀ j, worklistBase ≤ j → s.machine.rm j = 0 := by
  dsimp only
  let P := heapInitFront K tail
  let d := (max 2 m).log2 + 1
  let width := 2 ^ d
  let stride := 2 * width
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  let b := canonicalSampledBases n m
  let H := (List.range G.length).filter (fun i => decide (ω i < p))
  let before409 := forestInitFront K []
  have len409 : before409.length = 409 := by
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
    have hlay : before409 = indexedScanFront K [] ++
        (forestInitPrefix K).map (OnlinePlacement.relocateOnline 294) := by
      simp only [before409, forestInitFront, forestInitTail, indexedScanFront, sampledScanFront,
        List.append_nil, List.append_assoc]
    rw [hlay, List.length_append, List.length_map, len294, lenPre]
  have layout : placedOnlineBlock before409 heapInitCode tail = P := by
    dsimp only [placedOnlineBlock, P, heapInitFront, heapInitTail, before409,
      forestInitFront, forestInitTail, indexedScanFront, sampledScanFront]
    rw [← len409]
    simp only [before409, forestInitFront, forestInitTail, indexedScanFront, sampledScanFront,
      List.append_assoc, List.append_nil]
  obtain ⟨k0, hk0, halves, w, h0⟩ := forestInitFront_correct K n m T η G S S' ω (heapInitTail K tail)
    hK hg hm hw hη hdense hnp
  let s0 := interaction P n m 0 T η G true S ω k0
  have hP_eq : interaction (forestInitFront K (heapInitTail K tail)) n m 0 T η G true S ω k0 = s0 := rfl
  dsimp only at h0
  rw [hP_eq] at h0
  obtain ⟨pc0, hr0, hd0, wk0, hist0, live0, outs0, msg0, inv0, w0, bases0, ro0,
    n119_0, le151_0, dir0, n0_0, n100_0, n111_0, n112_0, n113_0, n114_0, n117_0, n118_0,
    n120_0, n121_0, n122_0, n133_0, n134_0, n153_0, n156_0, r20_0, r45_0, r131_0, r140_0, r141_0,
    ptrs0, parents0, leaves0, forInv0, rm0⟩ := h0
  have hne : G ≠ [] := by rintro rfl; simp at hdense
  have hflush := BudgetReplay.refreshRun_flushPending K m n G η T false S' ω 0 G rfl
    (by cases G <;> simp_all [budgetRefreshRun])
  have href_live : (budgetRefreshRun K m n G η T false S' ω G.length).live = G := by
    simpa [budgetRefreshRun] using hflush.live
  let table := s0.machine.nr 151
  let arena := table + n + stride + m + stride
  let counterHeapBase := arena + n * stride
  let degreeHeapBase := counterHeapBase + stride
  let worklistBase := degreeHeapBase + stride
  let a0 := {s0.machine with pc := 0}
  have hm_pow : m < 2 ^ d := by
    dsimp only [d]
    rw [Nat.log2_eq_log_two]
    exact lt_of_le_of_lt (le_max_right 2 m) (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (max 2 m))
  have hle_n : n ≤ 2 ^ d := by omega
  have hcap_G : G.length ≤ 2 ^ d := by omega
  have hdisj := canonicalSampledBases_disjoint n m
  let degH : Fin n → ℝ := fun v => degree n (budgetRefreshRun K m n G η T false S' ω G.length).H v
  let degG : Fin n → ℝ := fun v => degree n G v
  have hdegH_eq (v : Fin n) : s0.machine.nm (b.degHBase + v.val) < 2 ^ (d + 1) ∧
      (s0.machine.nm (b.degHBase + v.val) : ℝ) * p⁻¹ = degH v := by
    constructor
    · rw [inv0.deg_eq v.val v.isLt]
      have hl := halves_length_lt_pow inv0 v
      change (halves v.val).length ≤ 2 * m at hl
      rw [pow_succ']
      omega
    · rw [← packed_sampled_degree b G H halves w s0.machine v p⁻¹ inv0 w0]
      change degree n (readOutput s0.machine) v = degH v
      rw [ro0]
  have hdegG_eq (v : Fin n) : s0.machine.rm (s0.machine.nm (table + v.val) + 1) = degG v := by
    rw [ptrs0 v.val v.isLt]
    exact activeLeaves_full_degree n d G s0.machine.rm (vertexTreeBase arena d v.val)
      hg hw hcap_G v (forInv0.tree v.val v.isLt)
  have hsepDeg : ∀ v : Fin n, b.degHBase + v.val < counterHeapBase := by
    intro v
    have hd_s := hdisj.hheadH; have hd_nx := hdisj.hnextH; have hd_pv := hdisj.hprevH
    have hd_ei := hdisj.hedgeId; have hd_eu := hdisj.hedgeU; have hd_ev := hdisj.hedgeV
    have hd_hi := hdisj.hhalfIdx
    dsimp only [b, canonicalSampledBases, counterHeapBase, arena, table] at n119_0 le151_0 hd_s hd_nx hd_pv hd_ei hd_eu hd_ev hd_hi ⊢
    omega
  have hsepTab : ∀ v : Fin n, table + v.val < counterHeapBase ∧
      s0.machine.nm (table + v.val) + 1 < counterHeapBase := by
    intro v
    have hvlt : v.val < n := v.isLt
    refine ⟨by dsimp only [counterHeapBase, arena]; omega, ?_⟩
    rw [ptrs0 v.val hvlt]
    dsimp only [vertexTreeBase]
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
    have hmul : (v.val + 1) * (2 ^ d * 2) ≤ n * (2 ^ d * 2) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hvlt)
    rw [Nat.succ_mul] at hmul
    dsimp only [counterHeapBase, arena, stride, width, d] at hmul hpow ⊢
    rw [show (2 ^ ((max 2 m).log2 + 1) * 2 : ℕ) = 2 * 2 ^ ((max 2 m).log2 + 1) from Nat.mul_comm _ _] at hmul ⊢
    omega
  obtain ⟨k1, hk1, pc1, hr1, r135, r136, r137, r138, r139, r140, r141, nr1, rr1, hch, hdh, hframe1⟩ :=
    heapInitCode_correct a0 n m d arena b.degHBase table p⁻¹ (η * Δ / 2) degH degG
      hle_n rfl hr0 n0_0 n100_0 bases0.hdegH n111_0 n113_0 n114_0 n120_0 n133_0 n134_0 n156_0
      r20_0 r141_0 hsepDeg hsepTab hdegH_eq hdegG_eq
  let s1 := (arithmeticStep heapInitCode)^[k1] a0
  have pl := placed_online_iterate before409 tail heapInitCode n m 0 T k1 η G true S ω s0 a0 hd0 hr1
  rw [layout, len409] at pl
  have hst : {s0 with machine := arithmeticAt 409 a0} = s0 := by
    simp [a0, arithmeticAt, ← pc0]
  rw [hst] at pl
  refine ⟨k1 + k0, by dsimp only [d, width, stride] at hk0 hk1 ⊢; omega, halves, w, ?_⟩
  have hfinal : interaction P n m 0 T η G true S ω (k1 + k0) =
      {s0 with machine := arithmeticAt 409 s1, work := s0.work + k1} := by
    change (onlineStep P n m 0 T η G true S ω)^[k1 + k0] _ = _
    rw [Function.iterate_add_apply]
    exact pl
  rw [hfinal]
  have s1_pres_nr (r : ℕ) (ha : r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) (hb : r ≠ 14)
      (hc : r < 135 ∨ 141 < r) : s1.nr r = s0.machine.nr r :=
    nr1 r ha hb hc
  have s1_table : s1.nr 151 = table := s1_pres_nr 151 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inr (by decide))
  have s1_below_counter (addr : ℕ) (ha : addr < counterHeapBase) :
      s1.nm addr = s0.machine.nm addr ∧ s1.rm addr = s0.machine.rm addr :=
    hframe1 addr (Or.inl ha)
  have inv_final : SampledGraphInv b G H halves w s1.nm s1.rm := by
    apply sampledGraphInv_congr_below hdisj inv0
    · intro addr ha
      have hlt : addr < counterHeapBase := by
        dsimp only [canonicalSampledBases, counterHeapBase, arena, table] at n119_0 le151_0 ha ⊢
        omega
      exact (s1_below_counter addr hlt).1
    · intro addr ha
      have hlt : addr < counterHeapBase := by
        have hm0 : b.m ≤ counterHeapBase := by
          dsimp only [b, canonicalSampledBases, counterHeapBase, arena]
          omega
        exact ha.trans_le hm0
      exact (s1_below_counter addr hlt).2
  have bases_final : SampledBaseRegs b s1.nr := by
    rcases bases0 with ⟨a, c, d', e, f, g, i, j, k, l⟩
    constructor <;> rw [s1_pres_nr _ (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))] <;> assumption
  have ro_eq : readOutput (arithmeticAt 409 s1) = readOutput s0.machine := by
    have h1 := sampledGraph_readOutput inv_final
    have h2 := sampledGraph_readOutput inv0
    simpa [readOutput, arithmeticAt] using h1.trans h2.symm
  have hd_score : degreeViolationScore (budgetRefreshRun K m n G η T false S' ω G.length) η Δ =
      fun v => if η * Δ / 2 < |degH v - degG v| then 1 else 0 := by
    funext v
    simp [degreeViolationScore, degH, degG, href_live]
  dsimp only [arithmeticAt]
  rw [s1_table]
  refine ⟨by change 409 + s1.pc = 532; rw [pc1], hr1, hd0,
    by change s0.work + k1 = k1 + k0; rw [wk0]; omega,
    hist0, live0, outs0, msg0, inv_final, w0, bases_final, ro_eq.trans ro0, href_live,
    (s1_pres_nr 119 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))).trans n119_0,
    by rw [s1_pres_nr 119 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))]; exact le151_0,
    fun j hj => by
      rw [s1_pres_nr 119 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))]
      have hd := dir0 j hj
      exact ⟨(s1_below_counter _ (by
        have hlt_tab : s0.machine.nr 119 + G[j].id < counterHeapBase := by
          have hhd := hd.2
          dsimp only [counterHeapBase, arena, table] at hhd ⊢
          omega
        exact hlt_tab)).1.trans hd.1, hd.2⟩,
    (s1_pres_nr 0 (Or.inl (by decide)) (by decide) (Or.inl (by decide))).trans n0_0,
    (s1_pres_nr 100 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))).trans n100_0,
    (s1_pres_nr 111 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))).trans n111_0,
    (s1_pres_nr 112 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))).trans n112_0,
    (s1_pres_nr 113 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))).trans n113_0,
    (s1_pres_nr 114 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))).trans n114_0,
    (s1_pres_nr 117 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))).trans n117_0,
    (s1_pres_nr 118 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))).trans n118_0,
    (s1_pres_nr 120 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))).trans n120_0,
    (s1_pres_nr 121 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))).trans n121_0,
    (s1_pres_nr 122 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))).trans n122_0,
    (s1_pres_nr 133 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))).trans n133_0,
    (s1_pres_nr 134 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inl (by decide))).trans n134_0,
    r135, r136, r137, r138, r139, r140, r141,
    (s1_pres_nr 153 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inr (by decide))).trans n153_0,
    (s1_pres_nr 156 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (Or.inr (by decide))).trans n156_0,
    (rr1 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r20_0,
    (rr1 45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r45_0,
    (rr1 131 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r131_0,
    (rr1 140 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r140_0,
    (rr1 141 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r141_0,
    fun j hj => (s1_below_counter (table + j) (by dsimp [counterHeapBase, arena]; omega)).1.trans (ptrs0 j hj),
    fun x hx => (s1_below_counter (table + n + stride + m + x) (by
      have hx' : x < stride := by rw [show stride = width * 2 from Nat.mul_comm 2 width]; exact hx
      dsimp [counterHeapBase, arena]; omega)).1.trans (parents0 x hx),
    fun j hj => ⟨(s1_below_counter _ (by
        have hjp : j < width := hj.trans_le hcap_G
        have h1lt : table + n + (width + j) < table + n + stride := by
          dsimp only [stride]; rw [two_mul]; exact Nat.add_lt_add_left (Nat.add_lt_add_left hjp _) _
        dsimp only [counterHeapBase, arena, stride, width, d, table] at h1lt ⊢; omega)).1.trans (leaves0 j hj).1,
      (s1_below_counter _ (by
        have hjm : j < m := hj.trans_le hm
        dsimp only [counterHeapBase, arena, stride, width, d, table]; omega)).1.trans (leaves0 j hj).2⟩,
    ⟨fun u hu => validActiveTree_congr_below d 1 (forInv0.tree u hu) fun x hx =>
        (s1_below_counter (vertexTreeBase arena d u + x) (by
          dsimp only [vertexTreeBase]
          have hmul : (u + 1) * (2 ^ d * 2) ≤ n * (2 ^ d * 2) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hu)
          rw [Nat.succ_mul] at hmul
          dsimp only [counterHeapBase, stride, width]
          rw [show (2 ^ d * 2 : ℕ) = 2 * 2 ^ d from Nat.mul_comm _ _] at hmul ⊢
          omega)).2,
      fun u hu l hlo hhi hact x hx => by
        have hlt : vertexTreeBase arena d u + x < counterHeapBase := by
          have hxp : x < 2 ^ d * 2 := (heapUpdatePath_le hx).trans_lt hhi
          have hmul : (u + 1) * (2 ^ d * 2) ≤ n * (2 ^ d * 2) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hu)
          rw [Nat.succ_mul] at hmul
          dsimp only [vertexTreeBase, counterHeapBase, stride, width]
          rw [show (2 ^ d * 2 : ℕ) = 2 * 2 ^ d from Nat.mul_comm _ _] at hmul ⊢
          omega
        exact (s1_below_counter _ hlt).1.trans (forInv0.parents u hu l hlo hhi hact x hx)⟩,
    hch, hd_score ▸ hdh, fun j hj => (hframe1 j (Or.inr hj)).2.trans (rm0 j (by
      try dsimp only [worklistBase, degreeHeapBase, counterHeapBase, arena, stride, width, d, table] at hj ⊢; omega))⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem budgetRefreshRun_init_fields (K m n : ℕ) (G : Graph) (η : ℝ) (T : ℕ)
    (S' : Strategy) (ω : ℕ → ℝ) (hne : G ≠ []) :
    ∀ k ≤ G.length,
      let r := budgetRefreshRun K m n G η T false S' ω k
      r.live = G ∧ r.pending = G.drop k ∧ r.estimated = (fun _ => 0) ∧
      r.refreshes = 0 ∧ r.counterRepairs = 0 ∧ r.deletions = 0 ∧ r.stopped = false ∧
      r.history = ([], [], (List.range k).map ω) := by
  intro k hk
  induction k with
  | zero =>
    have hne' : G.isEmpty = false := by cases G with | nil => exact (hne rfl).elim | cons _ _ => rfl
    simp [budgetRefreshRun, hne']
  | succ k ih =>
    obtain ⟨hl, hp, he, hr, hc, hd, hs, hh⟩ := ih (by omega)
    have hlt : k < G.length := hk
    have hdrop : G.drop k = G[k] :: G.drop (k + 1) := List.drop_eq_getElem_cons hlt
    dsimp only
    rw [budgetRefreshRun, budgetRefreshStep]
    dsimp only
    simp only [hs, hp, hdrop, Bool.false_eq_true, ↓reduceIte]
    simp [hl, hp, hdrop, he, hr, hc, hd, hs, hh, Bool.false_eq_true, List.range_succ]

private theorem sampledRefreshProgram_init (K n m T : ℕ) (η : ℝ) (G : Graph) (S S' : Strategy)
    (ω : ℕ → ℝ) (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1) :
    let d := (max 2 m).log2 + 1
    let width := 2 ^ d
    let H := (List.range G.length).filter (fun i => decide (ω i < budgetSamplingRate K m η (initialMaxDegree n G)))
    ∃ k ≤ (61 + 106 * G.length + (12 * n + 15 * G.length + 8 +
        (6 * ((max 2 m).log2 + 1) + ((max 2 m).log2 + 1) * (5 * (max 2 m).log2 + 10) + 32))) +
        4 + ((6 * d + 22) + (6 * n + 10) + (7 * width + 5) + (8 * G.length + 2) +
          ((24 * (d + 1) + 24) * G.length + 3)) +
        (12 + (9 * width + 14 * (width - 1) + 11) +
          ((25 + (d + 1) * (5 * d + 10)) * width + 14 * (width - 1) + 12)),
      ∃ halves w,
        let s := interaction (sampledRefreshProgram K) n m 0 T η G true S ω k
        let ref := budgetRefreshRun K m n G η T false S' ω G.length
        s.work = k ∧ s.history = ([], [], (List.range G.length).map ω) ∧
        s.outputs = [] ∧ s.message = ([], []) ∧
        ref.live = G ∧ ref.pending = [] ∧ ref.stopped = false ∧
        ref.refreshes = 0 ∧ ref.deletions = 0 ∧ ref.history = ([], [], (List.range G.length).map ω) ∧
        SampledLoopInv K n m T η G s H halves w (fun j => decide (j < G.length)) ref := by
  dsimp only
  have hne : G ≠ [] := by rintro rfl; simp at hdense
  obtain ⟨k, hk, halves, w, h⟩ := heapInitFront_correct K n m T η G S S' ω sampledLoopTail
    hK hg hm hw hη hdense hnp
  have hs_eq : interaction (heapInitFront K sampledLoopTail) n m 0 T η G true S ω k =
      interaction (sampledRefreshProgram K) n m 0 T η G true S ω k := rfl
  dsimp only at h
  rw [hs_eq] at h
  obtain ⟨hpc, hhh, hd, hwk, hhist, hG, houts, hmsg, hinv, hwt, hbases, hro, href_live,
    h119, h119le, hdir, h0, h100, h111, h112, h113, h114, h117, h118, h120, h121, h122, h133, h134,
    h135, h136, h137, h138, h139, h140, h141, h153, h156, hr20, _, hr131, hr140, hr141,
    htab, hlinks, hleaves, hforest, hch, hdh, _⟩ := h
  obtain ⟨hrl, hrp, hre, hrr, _, hrd, hrs, hrhist⟩ :=
    budgetRefreshRun_init_fields K m n G η T S' ω hne G.length le_rfl
  refine ⟨k, hk, halves, w, hwk, hhist, houts, hmsg, hrl, by simpa using hrp, hrs, hrr, hrd, hrhist, ?_⟩
  refine ⟨⟨hpc, hhh, hd, hinv, hwt, hbases, hro, hG.trans hrl.symm, ?_, ?_, ?_,
    by simpa using hrp, hrs, fun _ => by simp [hre], ⟨h119, h119le⟩, hdir, h120,
    h0, h100, h111, h112, h113, h114, h117, h118, h121, h122, h133, h134, h135,
    by rw [h135]; exact h136, by rw [h136]; exact h137, by rw [h137]; exact h138,
    by rw [h138]; exact h139, by rw [h135]; exact h140, by rw [h136]; exact h141,
    h153, by rw [h135]; exact h156, hr20, hr131, hr140, hr141,
    ?_, ?_, ?_, ?_, ?_⟩, by rw [h136]; exact hdh⟩
  · rw [hrl, list_filter_decide_lt]
    apply List.ext_getElem (by simp)
    intro i hi1 _
    simp [List.getD_eq_getElem?_getD, hi1]
  · intro j hj; simp [hj]
  · intro j hj; simp [hj, hrl, List.getElem_mem hj]
  · intro j hj; rw [h153]; exact htab j hj
  · intro x hx; rw [h118]; exact hlinks x hx
  · intro j hj; rw [h117, h121]; exact hleaves j hj
  · rw [h153]; exact hforest
  · rw [hre, h135]; exact hch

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

private theorem increased_at_uniform (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (h : s.history.2.2.length < (onlineStep P n m 0 T η G true S ω s).history.2.2.length) :
    s.done = false ∧ s.machine.halted = false ∧ ∃ r, P[s.machine.pc]? = some (.uniform r) := by
  by_cases hd : s.done
  · simp [onlineStep,hd] at h
  by_cases hh : s.machine.halted
  · simp [onlineStep,hh] at h
  refine ⟨by simpa using hd,by simpa using hh,?_⟩
  cases he : P[s.machine.pc]? with
  | none => simp [onlineStep,hd,hh,he] at h
  | some op =>
    cases op <;> simp [onlineStep,hd,hh,he] at h ⊢
    repeat' split at h
    all_goals exact (lt_irrefl _ h).elim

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

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem prefix_uniform_at (P : OnlineProgram) (n m T k d : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ)
    (h : d < (interaction P n m 0 T η G true S ω k).history.2.2.length) :
    ∃ i < k, awaitsRAMDraw P (interaction P n m 0 T η G true S ω i) d := by
  classical
  let s := interaction P n m 0 T η G true S ω
  let count := fun i => (s i).history.2.2.length
  have hex : ∃ i, d < count i := ⟨k,h⟩
  let t := Nat.find hex
  have hh : d < count t := Nat.find_spec hex
  have ht : t ≤ k := Nat.find_min' hex h
  have h0 : count 0 = 0 := rfl
  have hn : t ≠ 0 := by intro he; rw [he,h0] at hh; omega
  have hprev : ¬d < count (t-1) := Nat.find_min hex (show t-1<t by omega)
  have hsuc : t-1+1=t := by omega
  have hs : onlineStep P n m 0 T η G true S ω (s (t-1)) = s t := by
    conv_rhs => rw [← hsuc]
    change _ = (onlineStep P n m 0 T η G true S ω)^[t-1+1] _
    rw [Function.iterate_succ_apply']
    rfl
  have hi : (s (t-1)).history.2.2.length <
      (onlineStep P n m 0 T η G true S ω (s (t-1))).history.2.2.length := by
    rw [hs]; change count (t-1) < count t; omega
  obtain ⟨hd,hq,r,hr⟩ := increased_at_uniform _ _ _ _ _ _ _ _ _ hi
  have hc : count t = count (t-1)+1 := by
    change (s t).history.2.2.length = _
    rw [← hs]; simp [onlineStep,hd,hq,hr,count]
  exact ⟨t-1,by omega,hd,hq,by change count (t-1) = d; omega,r,hr⟩

private theorem sampled_init_mode_zero (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1) (d : ℕ) (hd : d < G.length) :
    sampledRAMMode K n m T η G S ((List.range d).map ω) = 0 := by
  let pre := heapInitFront K []
  obtain ⟨k,_,_,_,_,_,_,_,hhist,_⟩ := heapInitFront_correct K n m T η G S S ω [] hK hg hm hw hη hdense hnp
  have hlen : (interaction pre n m 0 T η G true S ω k).history.2.2.length = G.length := by rw [hhist]; simp
  obtain ⟨i,_,hwait⟩ := prefix_uniform_at pre n m T k d η G S ω (hlen.symm ▸ hd)
  let s := interaction pre n m 0 T η G true S ω i
  obtain ⟨hd0,hh0,hc,r,hr⟩ := hwait
  have hpc : s.machine.pc < pre.length := (List.getElem?_eq_some_iff.mp hr).1
  have hfull := OnlinePlacement.iterate_of_running [] pre sampledLoopTail n m 0 T i η G true S ω {G := G} hh0
  have hz : ∀ op, OnlinePlacement.relocateOnline 0 op = op := by
    intro op
    cases op with
    | core a => cases a <;> simp [OnlinePlacement.relocateOnline,relocateArithmetic]
    | _ => rfl
  have hmap : pre.map (OnlinePlacement.relocateOnline 0) = pre := by
    rw [show OnlinePlacement.relocateOnline 0 = id from funext hz,List.map_id]
  have hzero (a : InteractionState) : {a with machine := arithmeticAt 0 a.machine} = a := by
    cases a with | mk m => cases m; simp [arithmeticAt]
  have hf : interaction (sampledRefreshProgram K) n m 0 T η G true S ω i = s := by
    rw [sampledRefreshProgram_split_tail]
    change (onlineStep (pre++sampledLoopTail) n m 0 T η G true S ω)^[i] _ = _
    dsimp only [List.length_nil,List.nil_append] at hfull
    rw [hmap,hzero] at hfull
    exact hfull
  have hn : s.machine.pc ≠ 717 := by rw [show pre.length = 532 from heapInitFront_nil_length K] at hpc; omega
  have hw' : awaitsRAMDraw (sampledRefreshProgram K) (interaction (sampledRefreshProgram K) n m 0 T η G true S ω i)
      ((List.range d).map ω).length := by
    rw [hf,List.length_map,List.length_range]
    refine ⟨hd0,hh0,hc,r,?_⟩
    rw [sampledRefreshProgram_split_tail,List.getElem?_append_left hpc]; exact hr
  have hh := sampledRAMMode_at_draw K n m T η G S ω i _ (fun _ _ => by simp) hw'
  simpa only [hf,if_neg hn] using hh

/-- Initialization consumes one unchanged reference uniform per input edge. -/
private theorem sampled_init_coupled_prefix (K n m T N : ℕ) (η q : ℝ) (G : Graph) (S : Strategy)
    (raw : ℕ → ℝ) (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1) (hN : G.length ≤ N) :
    let mode := sampledRAMMode K n m T η G S
    let advance := fun (xs : List ℝ) y => xs ++ [y]
    let ram := adaptiveTapeCoupling q mode advance N [] raw
    let cur := fun i => referenceCursor q mode advance i [] raw
    (∀ d ≤ G.length, cur d = d) ∧ ∀ d < G.length, ram d = raw d := by
  intro mode advance ram cur
  have hnext (d : ℕ) (hd : d < G.length) : ram d = raw (cur d) ∧ cur (d+1) = cur d+1 := by
    have h := encoded_draw_and_cursor q mode d (N-(d+1)) [] raw
    rw [show d+1+(N-(d+1)) = N by omega] at h
    change ram d = (adaptiveStep q (mode ([] ++ (List.range d).map ram)) (fun i => raw (cur d+i))).1 ∧
      cur (d+1) = cur d+adaptiveReadCount q (mode ([] ++ (List.range d).map ram)) (fun i => raw (cur d+i)) at h
    simp only [List.nil_append] at h
    have h0 := sampled_init_mode_zero K n m T η G S ram hK hg hm hw hη hdense hnp d hd
    change mode _ = 0 at h0
    rw [h0] at h
    simpa only [adaptiveStep,adaptiveReadCount,Nat.add_zero] using h
  have hc (d) (hd : d ≤ G.length) : cur d = d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [(hnext d (by omega)).2,ih (by omega)]
  exact ⟨hc,fun i hi => (hnext i hi).1.trans (congrArg raw (hc i hi.le))⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

open scoped Classical

private theorem output_step (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    (onlineStep P n m 0 T η G true S ω s).outputs.length =
      if s.done = false ∧ s.machine.halted = false ∧ P[s.machine.pc]? = some .yield
      then s.outputs.length+1 else s.outputs.length := by
  classical
  by_cases hd : s.done
  · simp [onlineStep,hd]
  by_cases hh : s.machine.halted
  · simp [onlineStep,hh]
  cases he : P[s.machine.pc]? with
  | none => simp [onlineStep,hd,hh,he]
  | some op =>
    cases op <;> simp [onlineStep,hd,hh,he]
    repeat' split
    all_goals simp

private theorem freshQueryCount_from_outputs (P : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) :
    let run := interaction P n m 0 T η G true S ω
    let out := fun k => (run k).outputs.length
    let count := fun k => (run k).history.2.2.length
    (∀ a b d, a ≤ b → FreshQueryCount P run a d → out b = out a → FreshQueryCount P run b d) ∧
    (∀ a b d, a ≤ b → count a < d → out b = out (a+1) → FreshQueryCount P run b d) ∧
    (∀ k, out k < out (k+1) → awaitsRAMQuery P (run k) (count k)) := by
  classical
  intro run out count
  have hstep (k) : run (k+1) = onlineStep P n m 0 T η G true S ω (run k) := by
    exact Function.iterate_succ_apply' _ _ _
  have ho (k) : out (k+1) = if (run k).done = false ∧ (run k).machine.halted = false ∧
      P[(run k).machine.pc]? = some .yield then out k+1 else out k := by
    change (run (k+1)).outputs.length = _; rw [hstep,output_step]
  have hmo : Monotone out := monotone_nat_of_le_succ (fun k => by rw [ho]; split <;> omega)
  have hmc : Monotone count := monotone_nat_of_le_succ (fun k => by
    change _ ≤ (run (k+1)).history.2.2.length; rw [hstep]; apply onlineStep_drawCount_mono)
  have hinc {k d} (h : awaitsRAMQuery P (run k) d) : out (k+1) = out k+1 := by
    rw [ho,if_pos ⟨h.1,h.2.1,h.2.2.2⟩]
  refine ⟨?_,?_,?_⟩
  · intro a b d _ hf he j hj hy
    by_cases hja : j < a
    · exact hf j hja hy
    have h1 := hmo (show a ≤ j by omega)
    have h2 := hmo (show j+1 ≤ b by omega)
    have h3 := hinc hy
    omega
  · intro a b d _ hd he j hj hy
    by_cases hja : j ≤ a
    · have hm := hmc hja
      have hc : count j = d := hy.2.2.1
      omega
    have h1 := hmo (show a+1 ≤ j by omega)
    have h2 := hmo (show j+1 ≤ b by omega)
    have h3 := hinc hy
    omega
  · intro k hk
    rw [ho] at hk
    split at hk
    · next h => exact ⟨h.1,h.2.1,rfl,h.2.2⟩
    · omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

private theorem ref_prefix (e : CoupledInput) (ω τ : ℕ → ℝ) (i : ℕ) (h : ∀ j < i, ω j = τ j) :
    budgetRefreshRun e.K e.m e.n e.G e.η e.T false e.strategy ω i =
    budgetRefreshRun e.K e.m e.n e.G e.η e.T false e.strategy τ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [budgetRefreshRun,budgetRefreshRun, ih (fun j hj => h j (by omega))]
    simp only [budgetRefreshStep,h i (by omega)]

private theorem init_cost (n m g : ℕ) (hg : g ≤ m) :
    let d := (max 2 m).log2+1
    let width := 2^d
    (61+106*g+(12*n+15*g+8+(6*d+d*(5*(max 2 m).log2+10)+32)))+
        4+((6*d+22)+(6*n+10)+(7*width+5)+(8*g+2)+((24*(d+1)+24)*g+3))+
        (12+(9*width+14*(width-1)+11)+((25+(d+1)*(5*d+10))*width+14*(width-1)+12))
      ≤ 10000*(n+m+1)*(d+2)^2 := by
  intro d width
  have hM : max 2 m ≤ 2*(m+1) := by omega
  have hw : width ≤ 4*(m+1) := by
    dsimp [width,d]
    rw [pow_succ]
    have h := Nat.log2_self_le (show max 2 m ≠ 0 by omega)
    omega
  have ht : width-1 ≤ 4*(m+1) := by omega
  have hl : (max 2 m).log2 ≤ d := by dsimp [d]; omega
  calc
    _ ≤ (61+106*m+(12*n+15*m+8+(6*d+d*(5*d+10)+32)))+
        4+((6*d+22)+(6*n+10)+(7*(4*(m+1))+5)+(8*m+2)+((24*(d+1)+24)*m+3))+
        (12+(9*(4*(m+1))+14*(4*(m+1))+11)+((25+(d+1)*(5*d+10))*(4*(m+1))+14*(4*(m+1))+12)) := by gcongr
    _ ≤ _ := by ring_nf; omega

private theorem aligned_initial (e : CoupledInput) (v : e.Valid) :
    ∃ a : e.Node, e.Aligned a ∧ a.index = e.G.length ∧ a.s.outputs = [] ∧ a.r.refreshes = 0 ∧
      a.s.work ≤ 10000*(e.n+e.m+1)*((max 2 e.m).log2+3)^2 := by
  have hN : e.G.length ≤ e.N := by dsimp [N]; omega
  obtain ⟨hc,hr⟩ := sampled_init_coupled_prefix e.K e.n e.m e.T e.N e.η e.q e.G e.S e.raw
    v.Kpos v.graph v.capacity v.weights v.ηpos v.dense v.sampled hN
  obtain ⟨k,hk,halves,w,hwk,hh,hout,_,hl,hpend,hactive,hre,hdel,_,hinv⟩ :=
    sampledRefreshProgram_init e.K e.n e.m e.T e.η e.G e.S e.strategy e.ram
      v.Kpos v.graph v.capacity v.weights v.ηpos v.dense v.sampled
  let H := (List.range e.G.length).filter (fun i => decide (e.ram i < e.p))
  let model := budgetRefreshRun e.K e.m e.n e.G e.η e.T false e.strategy e.ram e.G.length
  let a : e.Node := ⟨k,e.G.length,model,H,halves,w,fun j => decide (j<e.G.length)⟩
  have he : model = a.r := ref_prefix e e.ram e.raw e.G.length hr
  have hd : a.draws = e.G.length := by
    change (e.run k).history.2.2.length = _; rw [show (e.run k).history = _ from hh]; simp
  have hv : ∀ j ∈ a.H, e.G.getD j ⟨0,0,0,0⟩ ∈ a.model.live := by
    intro j hj
    have hj' : j < e.G.length := List.mem_range.mp (List.mem_filter.mp hj).1
    change _ ∈ model.live; rw [show model.live = e.G from hl]
    simp [List.getD_eq_getElem?_getD,hj']
  have hfresh : FreshQueryCount e.P e.run a.clock a.draws := by
    apply (freshQueryCount_from_outputs e.P e.n e.m e.T e.η e.G e.S e.ram).1 0 a.clock a.draws (by omega)
    · intro j hj; omega
    · change (e.run k).outputs.length = 0
      rw [show (e.run k).outputs = [] from hout]; rfl
  have hsz := (init_cost e.n e.m e.G.length v.capacity)
  refine ⟨a,⟨hinv,hv,?_,?_,?_,?_,?_,hfresh⟩,rfl,hout,he ▸ hre,?_⟩
  · change HeaderMatches model a.r
    rw [he]; exact ⟨rfl,List.Perm.refl _,rfl,rfl⟩
  · exact he ▸ hpend
  · exact he ▸ hactive
  · change (e.run k).outputs.length = model.deletions
    rw [show (e.run k).outputs = [] from hout,show model.deletions = 0 from hdel]; rfl
  · rw [hd]; exact hc _ le_rfl
  · change (e.run k).work ≤ _
    rw [show (e.run k).work = k from hwk]; exact hk.trans hsz

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

set_option maxHeartbeats 3000000 in
theorem solution : (type_of% (@AdaptiveRefresh.Main.RAMImplementation.CoupledInput.aligned_initial)) :=
  @AdaptiveRefresh.Main.RAMImplementation.CoupledInput.aligned_initial


