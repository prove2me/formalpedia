-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_sparse_trace
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T00:50:45.986362+00:00
-- url     : https://prove2.me/submissions/7346aea6-2d14-4ee9-b7c2-1c290a3c6d0d

import Definitions.hex_52.hex_58.Def_AdaptiveRefresh_Main_Reduction_SchedulerSparseSteps
import Theorems.hex_cb.hex_7b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sparse_step_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private theorem sparseTrace_weightedDeliver_valid : (∀ {n m r : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (hg : ValidGraph n G) (hm : G.length ≤ m) (h : deliver n m r false G msg = some G'),
    ValidGraph n G' ∧ G'.length ≤ m) :=
  scheduler_sparse_step_specifications.2.2.1

private theorem sparseTrace_weightedDeliver_cases : (∀ {n m r : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (h : deliver n m r false G msg = some G'),
    (∃ e : Edge, msg = ([0,e.id,e.u,e.v],[e.weight]) ∧ G' = G ++ [e]) ∨
      (∃ id, msg = ([1,id],[]) ∧ (∃ e ∈ G, e.id = id) ∧
        G' = G.filter (fun e => e.id ≠ id))) :=
  scheduler_sparse_step_specifications.2.2.2.1

private theorem sparseTrace_weighted_dispatch : (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ),
    let ticks := if n = 0 then 5 else 6
    let q := interaction (unweightedSchedulerProgram child) n m r T ε G false S ω ticks
    q.machine.pc = (if n = 0 ∨ m ≤ n then 6 else 95) ∧ q.work = ticks ∧
      q.done = false ∧ q.machine.halted = false ∧ q.G = G ∧ q.outputs = [] ∧
      q.machine.nm = (fun _ => 0) ∧ q.machine.rm = (fun _ => 0) ∧
      q.machine.nr 32 = n ∧ q.machine.nr 25 = m) :=
  scheduler_sparse_step_specifications.2.2.2.2.1

private theorem sparseTrace_weighted_exact_setup : (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (hp : s.machine.pc = 6)
    (hh : s.machine.halted = false) (hd : s.done = false),
    let P := unweightedSchedulerProgram child
    let u := (onlineStep P n m r T ε G false S ω)^[11] s
    u.machine.pc = 17 ∧ u.work = s.work+11 ∧ u.machine.halted = false ∧ u.done = false ∧
    u.machine.nr 0 = 0 ∧ u.machine.nr 1 = 1 ∧ u.machine.nr 2 = 3*m+1 ∧
    u.machine.nr 41 = G.length ∧ u.machine.nr 48 = 3 ∧ u.machine.nr 49 = 1 ∧ u.machine.nr 50 = 0 ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.outputs = s.outputs ∧
    u.G = s.G ∧ u.history = s.history) :=
  scheduler_sparse_step_specifications.2.2.2.2.2.1

private theorem sparseTrace_weightedYield_append : (∀ (P : OnlineProgram) (n m r T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hy : P[s.machine.pc]? = some .yield),
    let u := onlineStep P n m r T ε G false S ω s
    u.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work+1⟩] ∧
    u.work = s.work+1 ∧ u.machine = {s.machine with pc := s.machine.pc+1} ∧
    (u.done = true ∨ ∃ msg, deliver n m r false s.G msg = some u.G ∧ u.message = msg)) :=
  scheduler_sparse_step_specifications.2.2.2.2.2.2.2.1

private theorem sparseTrace_weighted_exact_update_dispatch : (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 43) (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1)
    (tag id : ℕ) (hmsg : s.message.1.take 2 = [tag,id]),
    let P := unweightedSchedulerProgram child
    let u := (onlineStep P n m r T ε G false S ω)^[3] s
    u = {s with
      work := s.work+3
      machine := {s.machine with
        pc := if tag = 0 then 46 else 66
        nr := Function.update (Function.update s.machine.nr 10 tag) 3 id}}) :=
  scheduler_sparse_step_specifications.2.2.2.2.2.2.2.2.1

private theorem sparseTrace_weighted_exact_reads_row : (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (i : Fin G.length)
    (hp : s.machine.pc = 17) (hd : s.done = false) (hh : s.machine.halted = false)
    (hone : s.machine.nr 1 = 1) (hN : s.machine.nr 41 = G.length)
    (hNat : s.machine.nr 48 = 3*i.val+3) (hReal : s.machine.nr 49 = i.val+1)
    (hIndex : s.machine.nr 50 = i.val),
    let P := unweightedSchedulerProgram child
    let u := (onlineStep P n m r T ε G false S ω)^[9] s
    u.machine.pc = 26 ∧ u.work = s.work+9 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      u.done = false ∧ u.machine.halted = false ∧
      u.machine.nr 3 = G[i].id ∧ u.machine.nr 8 = G[i].u ∧ u.machine.nr 9 = G[i].v ∧
      u.machine.rr 0 = G[i].weight ∧ u.machine.nr 48 = 3*(i.val+1)+3 ∧
      u.machine.nr 49 = i.val+2 ∧ u.machine.nr 50 = i.val ∧
      u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
      u.machine.nr 0 = s.machine.nr 0 ∧ u.machine.nr 1 = 1 ∧
      u.machine.nr 2 = s.machine.nr 2 ∧ u.machine.nr 41 = G.length) :=
  scheduler_sparse_step_specifications.2.2.2.2.2.2.2.2.2.1

private theorem sparseTrace_weighted_exact_insert_block : (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (entry : ℕ)
    (he : entry = 26 ∨ entry = 51) (hp : s.machine.pc = entry)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (e : Edge) (hid : s.machine.nr 3 = e.id) (hu : s.machine.nr 8 = e.u)
    (hv : s.machine.nr 9 = e.v) (hw : s.machine.rr 0 = e.weight)
    (hcap : s.machine.nm 0 + 1 ≤ m),
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[14] s
    u.machine.pc = entry+14 ∧ u.done = false ∧ u.machine.halted = false ∧
      u.work = s.work+14 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      readOutput u.machine = readOutput s.machine ++ [e] ∧
      (∀ id, u.machine.nm ((3*m+1)+id) =
        if id = e.id then s.machine.nm 0+1 else s.machine.nm ((3*m+1)+id)) ∧
      (∀ i, i ≤ 3 ∨ 11 < i → u.machine.nr i = s.machine.nr i)) :=
  scheduler_sparse_step_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem sparseTrace_weighted_exact_advance_scan : (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 40) (hd : s.done = false) (hh : s.machine.halted = false)
    (h1 : s.machine.nr 1 = 1),
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[2] s
    u = {s with
      work := s.work+2
      machine := {s.machine with
        pc := 17
        nr := Function.update s.machine.nr 50 (s.machine.nr 50+1)}}) :=
  scheduler_sparse_step_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem sparseTrace_weightedPacked_find : (∀ {base : ℕ} {s : ArithmeticState} {G : Graph} {id : ℕ}
    (hIndex : WeightedPackedIndex base s) (hOutput : (readOutput s).Perm G)
    (hLive : ∃ e ∈ G, e.id = id),
    ∃ i < s.nm 0, s.nm (base+id) = i+1 ∧ ((readOutput s)[i]?).map Edge.id = some id) :=
  scheduler_sparse_step_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem sparseTrace_weightedPacked_insertIndex : (∀ {base : ℕ} {s u : ArithmeticState} {e : Edge}
    (hIndex : WeightedPackedIndex base s) (hFresh : e.id ∉ (readOutput s).map Edge.id)
    (hOutput : readOutput u = readOutput s ++ [e])
    (hDict : ∀ id, u.nm (base+id) = if id = e.id then s.nm 0+1 else s.nm (base+id)),
    WeightedPackedIndex base u) :=
  scheduler_sparse_step_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem sparseTrace_weightedPacked_deleteIndex : (∀ {base id slot : ℕ} {s u : ArithmeticState}
    (hIndex : WeightedPackedIndex base s) (hbase : 3*s.nm 0 < base)
    (hpos : s.nm (base+id) = slot+1) (hslot : slot < s.nm 0)
    (hnm : u.nm = Function.update (exactDeleteMemory s.nm base id) (base+id) 0)
    (hout : (readOutput u).Perm ((readOutput s).filter fun e => e.id ≠ id)),
    WeightedPackedIndex base u) :=
  scheduler_sparse_step_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem sparseTrace_weighted_exact_delete_block : (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 66) (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (id : ℕ) (hid : s.machine.nr 3 = id) (hlen : s.machine.nm 0 ≤ m)
    (slot : ℕ) (hslot : slot < s.machine.nm 0)
    (hpos : s.machine.nm (3*m+1+id) = slot+1)
    (hID : ((readOutput s.machine)[slot]?).map Edge.id = some id)
    (hnd : ((readOutput s.machine).map Edge.id).Nodup),
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[28] s
    u.machine.pc = 94 ∧ u.done = false ∧ u.machine.halted = false ∧
      u.work = s.work+28 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      (readOutput u.machine).Perm ((readOutput s.machine).filter fun e => e.id ≠ id) ∧
      u.machine.nm = Function.update (exactDeleteMemory s.machine.nm (3*m+1) id) (3*m+1+id) 0 ∧
      (∀ i, i ≤ 3 ∨ 19 < i → u.machine.nr i = s.machine.nr i)) :=
  scheduler_sparse_step_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

structure WeightedExactScan (m : ℕ) (G : Graph) (i : ℕ) (s : InteractionState) : Prop where
  pc : s.machine.pc = 17
  live : s.machine.halted = false
  active : s.done = false
  zeroReg : s.machine.nr 0 = 0
  oneReg : s.machine.nr 1 = 1
  baseReg : s.machine.nr 2 = 3*m+1
  endReg : s.machine.nr 41 = G.length
  natCursor : s.machine.nr 48 = 3*i+3
  realCursor : s.machine.nr 49 = i+1
  indexReg : s.machine.nr 50 = i
  packed : readOutput s.machine = G.take i
  indices : WeightedPackedIndex (3*m+1) s.machine

theorem weighted_exact_copy_step (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (i : Fin G.length) (hcap : G.length ≤ m) (hnd : (G.map Edge.id).Nodup)
    (hs : WeightedExactScan m G i.val s) :
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[25] s
    WeightedExactScan m G (i.val+1) u ∧ u.work = s.work+25 ∧
      u.G = s.G ∧ u.outputs = s.outputs := by
  let f := onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω
  let a := f^[9] s
  let b := f^[14] a
  have read := sparseTrace_weighted_exact_reads_row r n m T child ε G S ω s i hs.pc hs.active hs.live
    hs.oneReg hs.endReg hs.natCursor hs.realCursor hs.indexReg
  obtain ⟨haPc, haWork, haG, haOut, haDone, haLive, hid, hu, hv, hw, hnat, hreal, hind,
    hnm, hrm, hzero, hone, hbase, hend⟩ := read
  have how : readOutput a.machine = readOutput s.machine := by
    unfold readOutput
    rw [show a.machine.nm = _ from hnm, show a.machine.rm = _ from hrm]
  have hcount : a.machine.nm 0 = i.val := by
    have h := congrArg List.length (how.trans hs.packed)
    simpa [readOutput, List.length_take, min_eq_left i.isLt.le] using h
  have insert := sparseTrace_weighted_exact_insert_block r n m T child ε G S ω a 26 (Or.inl rfl) haPc
    haDone haLive (hzero.trans hs.zeroReg) hone (hbase.trans hs.baseReg) G[i] hid hu hv hw
    (by rw [hcount]; exact (Nat.succ_le_of_lt i.isLt).trans hcap)
  obtain ⟨hbPc, hbDone, hbLive, hbWork, hbG, hbOut, hbRead, hbDict, hbReg⟩ := insert
  have hFresh : G[i].id ∉ (readOutput a.machine).map Edge.id := by
    rw [how, hs.packed, List.map_take]
    have hidx : i.val < (G.map Edge.id).length := by simpa using i.isLt
    have hh := (List.take_sublist (i.val+1) (G.map Edge.id)).nodup hnd
    rw [List.take_succ_eq_append_getElem hidx, List.getElem_map] at hh
    intro he
    exact (List.nodup_append.mp hh).2.2 _ he _ (by simp) rfl
  have haIndex : WeightedPackedIndex (3*m+1) a.machine := by
    intro j hj
    have hMem : a.machine.nm = s.machine.nm := hnm
    change a.machine.nm _ = _
    rw [hMem]
    exact hs.indices j (by simpa only [hMem] using hj)
  have hbIndex : WeightedPackedIndex (3*m+1) b.machine :=
    sparseTrace_weightedPacked_insertIndex haIndex hFresh hbRead hbDict
  have hbOne := (hbReg 1 (Or.inl (by decide))).trans hone
  have advance := sparseTrace_weighted_exact_advance_scan r n m T child ε G S ω b hbPc hbDone hbLive hbOne
  have hsplit : f^[25] s = f^[2] b :=
    (Function.iterate_add_apply f 2 23 s).trans
      (congrArg (f^[2]) (Function.iterate_add_apply f 14 9 s))
  change f^[2] b = {b with
    work := b.work+2
    machine := {b.machine with
      pc := 17
      nr := Function.update b.machine.nr 50 (b.machine.nr 50+1)}} at advance
  change WeightedExactScan m G (i.val+1) (f^[25] s) ∧ _ ∧ _ ∧ _
  rw [hsplit, advance]
  refine ⟨⟨rfl, hbLive, hbDone, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbIndex⟩, ?_, ?_, ?_⟩
  · simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 50)]
    exact (hbReg 0 (Or.inl (by decide))).trans (hzero.trans hs.zeroReg)
  · simp only [Function.update_of_ne (by decide : (1 : ℕ) ≠ 50)]
    exact hbOne
  · simp only [Function.update_of_ne (by decide : (2 : ℕ) ≠ 50)]
    exact (hbReg 2 (Or.inl (by decide))).trans (hbase.trans hs.baseReg)
  · simp only [Function.update_of_ne (by decide : (41 : ℕ) ≠ 50)]
    exact (hbReg 41 (Or.inr (by decide))).trans hend
  · simp only [Function.update_of_ne (by decide : (48 : ℕ) ≠ 50)]
    exact (hbReg 48 (Or.inr (by decide))).trans hnat
  · simp only [Function.update_of_ne (by decide : (49 : ℕ) ≠ 50)]
    exact (hbReg 49 (Or.inr (by decide))).trans hreal
  · simp only [Function.update_self]
    exact congrArg (· + 1) ((hbReg 50 (Or.inr (by decide))).trans hind)
  · change readOutput b.machine = G.take (i.val+1)
    rw [hbRead, how, hs.packed, List.take_succ_eq_append_getElem i.isLt]
    simp only [Fin.getElem_fin]
  · change b.work+2 = s.work+25
    have hbw : b.work = a.work+14 := hbWork
    have haw : a.work = s.work+9 := haWork
    omega
  · exact hbG.trans haG
  · exact hbOut.trans haOut

/-- The input scan costs 25 charged instructions per input edge. -/
theorem weighted_exact_scan_prefix (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hcap : G.length ≤ m) (hnd : (G.map Edge.id).Nodup)
    (hs : WeightedExactScan m G 0 s) (j : ℕ) (hj : j ≤ G.length) :
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[25*j] s
    WeightedExactScan m G j u ∧ u.work = s.work+25*j ∧
      u.G = s.G ∧ u.outputs = s.outputs := by
  let f := onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω
  induction j with
  | zero => exact ⟨hs,rfl,rfl,rfl⟩
  | succ j ih =>
    have hlt : j < G.length := by omega
    let t := f^[25*j] s
    obtain ⟨ht, hw, hg, ho⟩ := ih hlt.le
    obtain ⟨hu, hwork, hgraph, hout⟩ :=
      weighted_exact_copy_step r n m T child ε G S ω t ⟨j,hlt⟩ hcap hnd ht
    change WeightedExactScan m G (j+1) (f^[25*(j+1)] s) ∧ _ ∧ _ ∧ _
    rw [Nat.mul_succ, Nat.add_comm (25*j) 25, Function.iterate_add_apply]
    refine ⟨hu, ?_, hgraph.trans hg, hout.trans ho⟩
    exact (hwork.trans (congrArg (· + 25) hw)).trans (by omega)

theorem weighted_exact_exit_scan (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hs : WeightedExactScan m G G.length s) :
    onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω s =
      {s with machine := {s.machine with pc := 42}, work := s.work+1} := by
  have h17 : (unweightedSchedulerProgram child)[17]? =
      some (.core (.natBranch 41 50 42 18)) := rfl
  simp [onlineStep, arithmeticStep, List.getElem?_map, hs.pc, hs.active, hs.live,
    hs.endReg, hs.indexReg, h17]

theorem weighted_exact_reads_insertion (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (e : Edge)
    (hp : s.machine.pc = 46) (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (hm : s.message = ([0,e.id,e.u,e.v],[e.weight])) :
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[5] s
    u = {s with
      work := s.work+5
      machine := {s.machine with
        pc := 51
        nr := Function.update (Function.update (Function.update s.machine.nr 8 e.u) 7 3) 9 e.v
        rr := Function.update s.machine.rr 0 e.weight}} := by
  have h46 : (unweightedSchedulerProgram child)[46]? = some (.core (.natConst 7 2)) := rfl
  have h47 : (unweightedSchedulerProgram child)[47]? = some (.updateNat 8 7) := rfl
  have h48 : (unweightedSchedulerProgram child)[48]? = some (.core (.natConst 7 3)) := rfl
  have h49 : (unweightedSchedulerProgram child)[49]? = some (.updateNat 9 7) := rfl
  have h50 : (unweightedSchedulerProgram child)[50]? = some (.updateReal 0 0) := rfl
  simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, List.getElem?_map,
    hp, hd, hh, h0, hm, h46,h47,h48,h49,h50]
  funext i
  simp only [Function.update_apply]
  split_ifs <;> rfl

theorem weighted_exact_return_to_yield (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 65 ∨ s.machine.pc = 94)
    (hd : s.done = false) (hh : s.machine.halted = false) :
    onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω s =
      {s with work := s.work+1, machine := {s.machine with pc := 42}} := by
  have h65 : (unweightedSchedulerProgram child)[65]? = some (.core (.jump 42)) := rfl
  have h94 : (unweightedSchedulerProgram child)[94]? = some (.core (.jump 42)) := rfl
  rcases hp with hp | hp <;>
    simp [onlineStep, arithmeticStep, List.getElem?_map, hp, hd, hh, h65, h94]

structure WeightedExactReady (n m : ℕ) (s : InteractionState) : Prop where
  pc : s.machine.pc = 42
  live : s.machine.halted = false
  active : s.done = false
  zeroReg : s.machine.nr 0 = 0
  oneReg : s.machine.nr 1 = 1
  baseReg : s.machine.nr 2 = 3*m+1
  packed : (readOutput s.machine).Perm s.G
  indices : WeightedPackedIndex (3*m+1) s.machine
  valid : ValidGraph n s.G
  capacity : s.G.length ≤ m

theorem weighted_exact_scan_to_yield (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hs : WeightedExactScan m G 0 s) (hg : ValidGraph n G) (hcap : G.length ≤ m)
    (hcurrent : s.G = G) :
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[
      1+25*G.length] s
    WeightedExactReady n m u ∧ u.work = s.work+25*G.length+1 ∧ u.outputs = s.outputs := by
  let f := onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω
  let q := f^[25*G.length] s
  obtain ⟨hq, hw, hG, ho⟩ :=
    weighted_exact_scan_prefix r n m T child ε G S ω s hcap hg.1 hs G.length le_rfl
  have step := weighted_exact_exit_scan r n m T child ε G S ω q hq
  change f q = {q with machine := {q.machine with pc := 42}, work := q.work+1} at step
  change WeightedExactReady n m (f^[1+25*G.length] s) ∧ _ ∧ _
  rw [Function.iterate_add_apply, Function.iterate_one, step]
  have hG' : q.G = G := hG.trans hcurrent
  have hout : readOutput q.machine = G := hq.packed.trans (by simp)
  exact ⟨⟨rfl,hq.live,hq.active,hq.zeroReg,hq.oneReg,hq.baseReg,List.Perm.of_eq (hout.trans hG'.symm),
    hq.indices,hG'.symm ▸ hg,hG'.symm ▸ hcap⟩, congrArg (· + 1) hw, ho⟩

theorem weighted_exact_continue_delete (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (prior : Graph) (id : ℕ)
    (hp : s.machine.pc = 43) (hlive : s.machine.halted = false) (hactive : s.done = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (hpacked : (readOutput s.machine).Perm prior) (hindices : WeightedPackedIndex (3*m+1) s.machine)
    (hprior : ValidGraph n prior) (hcap : prior.length ≤ m)
    (hmsg : s.message = ([1,id],[])) (hdel : deliver n m r false prior s.message = some s.G)
    (hID : ∃ e ∈ prior, e.id = id) (hG : s.G = prior.filter (fun e => e.id ≠ id)) :
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[32] s
    WeightedExactReady n m u ∧ u.work = s.work+32 ∧ u.outputs = s.outputs := by
  let f := onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω
  let a := f^[3] s
  let b := f^[28] a
  have rA : a = {s with work := s.work+3, machine := {s.machine with
      pc := 66
      nr := Function.update (Function.update s.machine.nr 10 1) 3 id}} :=
    sparseTrace_weighted_exact_update_dispatch r n m T child ε G S ω s hp hactive hlive h0 h1 1 id (by simp [hmsg])
  have haMem : a.machine.nm = s.machine.nm := congrArg (fun x => x.machine.nm) rA
  have haOutput : readOutput a.machine = readOutput s.machine :=
    congrArg (fun x => readOutput x.machine) rA
  have haIndex : WeightedPackedIndex (3*m+1) a.machine := by
    unfold WeightedPackedIndex at hindices ⊢
    rw [haMem]
    exact hindices
  have haPacked : (readOutput a.machine).Perm prior := (List.Perm.of_eq haOutput).trans hpacked
  obtain ⟨slot, hslot, hpos, hslotID⟩ := sparseTrace_weightedPacked_find haIndex haPacked hID
  have hcap' : a.machine.nm 0 ≤ m := by
    have hCount : a.machine.nm 0 = prior.length := by simpa [readOutput] using haPacked.length_eq
    exact hCount.le.trans hcap
  have haNd : ((readOutput a.machine).map Edge.id).Nodup :=
    (haPacked.map Edge.id).nodup_iff.mpr hprior.1
  obtain ⟨hpc, hd, hl, hwork, hg, ho, hout, hnm, hregs⟩ :=
    sparseTrace_weighted_exact_delete_block r n m T child ε G S ω a (by simp [rA]) (by simp [rA,hactive])
      (by simp [rA,hlive]) (by simp [rA,h0]) (by simp [rA,h1]) (by simp [rA,hb])
      id (by simp [rA]) hcap' slot hslot hpos hslotID haNd
  have hbIndex : WeightedPackedIndex (3*m+1) b.machine :=
    sparseTrace_weightedPacked_deleteIndex haIndex (by omega) hpos hslot hnm hout
  have hgb : b.G = s.G := hg.trans (by rw [rA])
  have hout' : (readOutput b.machine).Perm b.G := by
    have h := hout.trans (haPacked.filter _)
    rw [hgb, hG]
    exact h
  have hresume := weighted_exact_return_to_yield r n m T child ε G S ω b (Or.inr hpc) hd hl
  change f b = {b with work := b.work+1, machine := {b.machine with pc := 42}} at hresume
  have hsplit : f^[32] s = f b :=
    (Function.iterate_add_apply f 1 31 s).trans
      (congrArg f (Function.iterate_add_apply f 28 3 s))
  change WeightedExactReady n m (f^[32] s) ∧ _ ∧ _
  rw [hsplit, hresume]
  obtain ⟨hvalid, hsize⟩ := sparseTrace_weightedDeliver_valid hprior hcap hdel
  refine ⟨⟨rfl,hl,hd,?_,?_,?_,hout',hbIndex, hgb.symm ▸ hvalid, hgb.symm ▸ hsize⟩, ?_, ?_⟩
  · exact (hregs 0 (Or.inl (by decide))).trans (by simp [rA,h0])
  · exact (hregs 1 (Or.inl (by decide))).trans (by simp [rA,h1])
  · exact (hregs 2 (Or.inl (by decide))).trans (by simp [rA,hb])
  · have haWork : a.work = s.work+3 := by rw [rA]
    have hbWork : b.work = a.work+28 := hwork
    change b.work+1 = s.work+32
    omega
  · exact ho.trans (by rw [rA])

theorem weighted_exact_continue_insert (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (prior : Graph) (e : Edge)
    (hp : s.machine.pc = 43) (hlive : s.machine.halted = false) (hactive : s.done = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (hpacked : (readOutput s.machine).Perm prior) (hindices : WeightedPackedIndex (3*m+1) s.machine)
    (hprior : ValidGraph n prior) (hcap : prior.length ≤ m)
    (hmsg : s.message = ([0,e.id,e.u,e.v],[e.weight]))
    (hdel : deliver n m r false prior s.message = some s.G) (hG : s.G = prior ++ [e]) :
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[23] s
    WeightedExactReady n m u ∧ u.work = s.work+23 ∧ u.outputs = s.outputs := by
  let f := onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω
  let a := f^[3] s
  let c := f^[5] a
  let b := f^[14] c
  have rA : a = {s with work := s.work+3, machine := {s.machine with
      pc := 46
      nr := Function.update (Function.update s.machine.nr 10 0) 3 e.id}} :=
    sparseTrace_weighted_exact_update_dispatch r n m T child ε G S ω s hp hactive hlive h0 h1 0 e.id (by simp [hmsg])
  have rC : c = {a with work := a.work+5, machine := {a.machine with
      pc := 51
      nr := Function.update (Function.update (Function.update a.machine.nr 8 e.u) 7 3) 9 e.v
      rr := Function.update a.machine.rr 0 e.weight}} :=
    weighted_exact_reads_insertion r n m T child ε G S ω a e (by simp [rA]) (by simp [rA,hactive])
      (by simp [rA,hlive]) (by simp [rA,h0]) (by simp [rA,hmsg])
  have hcMem : c.machine.nm = s.machine.nm := by simp [rC,rA]
  have hcOutput : readOutput c.machine = readOutput s.machine := by
    unfold readOutput
    rw [hcMem, show c.machine.rm = s.machine.rm by simp [rC,rA]]
  have hcIndex : WeightedPackedIndex (3*m+1) c.machine := by
    unfold WeightedPackedIndex at hindices ⊢
    rw [hcMem]
    exact hindices
  obtain ⟨hvalid, hsize⟩ := sparseTrace_weightedDeliver_valid hprior hcap hdel
  have hcPacked : (readOutput c.machine).Perm prior := (List.Perm.of_eq hcOutput).trans hpacked
  have hcCap : c.machine.nm 0 + 1 ≤ m := by
    have hCount : c.machine.nm 0 = prior.length := by simpa [readOutput] using hcPacked.length_eq
    have h := hsize
    rw [hG] at h
    simpa [hCount] using h
  obtain ⟨hpc, hd, hl, hwork, hg, ho, hout, hdict, hregs⟩ :=
    sparseTrace_weighted_exact_insert_block r n m T child ε G S ω c 51 (Or.inr rfl)
      (by simp [rC]) (by simp [rC,rA,hactive]) (by simp [rC,rA,hlive])
      (by simp [rC,rA,h0]) (by simp [rC,rA,h1]) (by simp [rC,rA,hb])
      e (by simp [rC,rA]) (by simp [rC]) (by simp [rC]) (by simp [rC]) hcCap
  have hfresh : e.id ∉ (readOutput c.machine).map Edge.id := by
    have hnd := hvalid.1
    rw [hG, List.map_append, List.map_singleton] at hnd
    intro he
    exact (List.nodup_append.mp hnd).2.2 _ ((hcPacked.map Edge.id).mem_iff.mp he) _ (by simp) rfl
  have hbIndex : WeightedPackedIndex (3*m+1) b.machine :=
    sparseTrace_weightedPacked_insertIndex hcIndex hfresh hout hdict
  have hgb : b.G = s.G := hg.trans (by simp [rC,rA])
  have hout' : (readOutput b.machine).Perm b.G := by
    rw [hgb, hG]
    exact (List.Perm.of_eq hout).trans (hcPacked.append_right [e])
  have hresume := weighted_exact_return_to_yield r n m T child ε G S ω b (Or.inl hpc) hd hl
  change f b = {b with work := b.work+1, machine := {b.machine with pc := 42}} at hresume
  have hsplit : f^[23] s = f b :=
    (Function.iterate_add_apply f 1 22 s).trans
      (congrArg f ((Function.iterate_add_apply f 14 8 s).trans
        (congrArg (f^[14]) (Function.iterate_add_apply f 5 3 s))))
  change WeightedExactReady n m (f^[23] s) ∧ _ ∧ _
  rw [hsplit, hresume]
  refine ⟨⟨rfl,hl,hd,?_,?_,?_,hout',hbIndex,hgb.symm ▸ hvalid,hgb.symm ▸ hsize⟩, ?_, ?_⟩
  · exact (hregs 0 (Or.inl (by decide))).trans (by simp [rC,rA,h0])
  · exact (hregs 1 (Or.inl (by decide))).trans (by simp [rC,rA,h1])
  · exact (hregs 2 (Or.inl (by decide))).trans (by simp [rC,rA,hb])
  · have haWork : a.work = s.work+3 := by rw [rA]
    have hcWork : c.work = a.work+5 := by rw [rC]
    have hbWork : b.work = c.work+14 := hwork
    change b.work+1 = s.work+23
    omega
  · exact ho.trans (by simp [rC,rA])

/-- One exact-storage round emits the current weighted graph. If the
environment delivers an update, the program is ready to emit the next graph
after either a 24-step insertion round or a 33-step deletion round. -/
theorem weighted_exact_round (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hs : WeightedExactReady n m s) :
    let f := onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω
    let frame : Snapshot := ⟨s.G, readOutput s.machine, s.work+1⟩
    ((f s).done = true ∧ (f s).outputs = s.outputs ++ [frame]) ∨
    ∃ k, 1 ≤ k ∧ k ≤ 33 ∧
      WeightedExactReady n m (f^[k] s) ∧ (f^[k] s).work = s.work+k ∧
      (f^[k] s).outputs = s.outputs ++ [frame] := by
  let P := unweightedSchedulerProgram child
  let f := onlineStep P n m r T ε G false S ω
  let w := f s
  have hyield : P[s.machine.pc]? = some .yield := by rw [hs.pc]; rfl
  obtain ⟨hout, hwork, hmach, hsend⟩ :=
    sparseTrace_weightedYield_append P n m r T ε G S ω s hs.active hs.live hyield
  by_cases hdone : w.done = true
  · exact Or.inl ⟨hdone,hout⟩
  have hwActive : w.done = false := Bool.eq_false_iff.mpr hdone
  obtain ⟨msg, hd, hmsg⟩ := hsend.resolve_left hdone
  have hdel : deliver n m r false s.G w.message = some w.G := by rw [hmsg]; exact hd
  have hwPc : w.machine.pc = 43 := by rw [hmach]; simp [hs.pc]
  have hwLive : w.machine.halted = false := by rw [hmach]; exact hs.live
  have hw0 : w.machine.nr 0 = 0 := by rw [hmach]; exact hs.zeroReg
  have hw1 : w.machine.nr 1 = 1 := by rw [hmach]; exact hs.oneReg
  have hwBase : w.machine.nr 2 = 3*m+1 := by rw [hmach]; exact hs.baseReg
  have hwPacked : (readOutput w.machine).Perm s.G := by rw [hmach]; exact hs.packed
  have hwIndex : WeightedPackedIndex (3*m+1) w.machine := by rw [hmach]; exact hs.indices
  rcases sparseTrace_weightedDeliver_cases hdel with ⟨e, he, hg⟩ | ⟨id, hi, hLive, hg⟩
  · obtain ⟨hready, hw, hs'⟩ := weighted_exact_continue_insert r n m T child ε G S ω w s.G e
      hwPc hwLive hwActive hw0 hw1 hwBase hwPacked hwIndex hs.valid hs.capacity he hdel hg
    have hsplit : f^[24] s = f^[23] w := Function.iterate_add_apply f 23 1 s
    have hcost : (f^[23] w).work = s.work+24 := hw.trans (congrArg (· + 23) hwork)
    exact Or.inr ⟨24,by decide,by decide,hsplit.symm ▸ hready,
      hsplit.symm ▸ hcost,hsplit.symm ▸ hs'.trans hout⟩
  · obtain ⟨hready, hw, hs'⟩ := weighted_exact_continue_delete r n m T child ε G S ω w s.G id
      hwPc hwLive hwActive hw0 hw1 hwBase hwPacked hwIndex hs.valid hs.capacity hi hdel hLive hg
    have hsplit : f^[33] s = f^[32] w := Function.iterate_add_apply f 32 1 s
    have hcost : (f^[32] w).work = s.work+33 := hw.trans (congrArg (· + 32) hwork)
    exact Or.inr ⟨33,by decide,by decide,hsplit.symm ▸ hready,
      hsplit.symm ▸ hcost,hsplit.symm ▸ hs'.trans hout⟩

theorem weighted_exact_horizon (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hs : WeightedExactReady n m s) (ht : T ≤ s.outputs.length) :
    (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω s).done = true := by
  have hyield : (unweightedSchedulerProgram child)[s.machine.pc]? = some .yield := by
    rw [hs.pc]
    rfl
  simp [onlineStep, hs.active, hs.live, hyield, ht]

private def WeightedExactFrames (n m initialWork : ℕ) (frames : List Snapshot) : Prop :=
  ∀ j o, frames[j]? = some o →
    ValidGraph n o.G ∧ o.G.length ≤ m ∧ o.H.Perm o.G ∧ o.work ≤ initialWork+33*j+1

private theorem weightedExactFrames_append {n m initialWork : ℕ} {frames : List Snapshot}
    {frame : Snapshot} (h : WeightedExactFrames n m initialWork frames)
    (hv : ValidGraph n frame.G) (hc : frame.G.length ≤ m) (hp : frame.H.Perm frame.G)
    (hw : frame.work ≤ initialWork+33*frames.length+1) :
    WeightedExactFrames n m initialWork (frames ++ [frame]) := by
  intro j o ho
  by_cases hj : j < frames.length
  · rw [List.getElem?_append_left hj] at ho
    exact h j o ho
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hj)] at ho
    have he : j = frames.length := by
      by_contra! hn
      have hout : [frame][j-frames.length]? = none := List.getElem?_eq_none (by simp; omega)
      rw [hout] at ho
      contradiction
    subst j
    have heq : frame = o := by simpa using ho
    subst o
    exact ⟨hv,hc,hp,hw⟩

/-- Run the exact program through its remaining update horizon. At least
one further snapshot is appended, even if the first response is rejected. -/
theorem weighted_exact_finish (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (initialWork : ℕ)
    (fuel : ℕ) (s : InteractionState) (hs : WeightedExactReady n m s)
    (hf : T ≤ s.outputs.length+fuel) (hw : s.work ≤ initialWork+33*s.outputs.length)
    (hframes : WeightedExactFrames n m initialWork s.outputs) :
    let f := onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω
    ∃ k rest, (f^[k] s).done = true ∧
      (f^[k] s).outputs = s.outputs ++ ⟨s.G,readOutput s.machine,s.work+1⟩ :: rest ∧
      WeightedExactFrames n m initialWork (f^[k] s).outputs := by
  let f := onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω
  induction fuel generalizing s with
  | zero =>
    have done := weighted_exact_horizon r n m T child ε G S ω s hs (by omega)
    have hy : (unweightedSchedulerProgram child)[s.machine.pc]? = some .yield := by rw [hs.pc]; rfl
    have out := (sparseTrace_weightedYield_append _ n m r T ε G S ω s hs.active hs.live hy).1
    change (f s).outputs = _ at out
    refine ⟨1,[],done,out,?_⟩
    rw [Function.iterate_one, out]
    exact weightedExactFrames_append hframes hs.valid hs.capacity hs.packed (by
      change s.work+1 ≤ _
      omega)
  | succ fuel ih =>
    rcases weighted_exact_round r n m T child ε G S ω s hs with ⟨hd,ho⟩ |
      ⟨j, hjlo, hjhi, hready, hjwork, hjout⟩
    · refine ⟨1,[],hd,ho,?_⟩
      change (f s).outputs = _ at ho
      rw [Function.iterate_one, ho]
      exact weightedExactFrames_append hframes hs.valid hs.capacity hs.packed (by
        change s.work+1 ≤ _
        omega)
    · let t := f^[j] s
      have htLen : t.outputs.length = s.outputs.length+1 := by
        have h := congrArg List.length hjout
        simpa only [List.length_append, List.length_cons, List.length_nil] using h
      have htFrames : WeightedExactFrames n m initialWork t.outputs := by
        change t.outputs = _ at hjout
        rw [hjout]
        exact weightedExactFrames_append hframes hs.valid hs.capacity hs.packed (by
          change s.work+1 ≤ _
          omega)
      obtain ⟨k,tail,hDone,hOut,hFrames⟩ :=
        ih t hready (by omega) (by change t.work = _ at hjwork; omega) htFrames
      refine ⟨k+j, ⟨t.G,readOutput t.machine,t.work+1⟩ :: tail, ?_, ?_, ?_⟩
      · rw [Function.iterate_add_apply]
        exact hDone
      · rw [Function.iterate_add_apply]
        change (f^[k] t).outputs = _
        rw [hOut, hjout, List.append_assoc]
        rfl
      · rw [Function.iterate_add_apply]
        exact hFrames

/-- Enter the exact branch, initialize its cursors, and reach its first
yield after copying the input graph. -/
theorem weighted_exact_initialize (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hs : n = 0 ∨ m ≤ n)
    (hG : ValidGraph n G) (hcap : G.length ≤ m) :
    ∃ k, let s := interaction (unweightedSchedulerProgram child) n m r T ε G false S ω k
      WeightedExactReady n m s ∧ s.outputs = [] ∧ s.work ≤ 18+25*G.length := by
  let P := unweightedSchedulerProgram child
  let f := onlineStep P n m r T ε G false S ω
  let ticks := if n = 0 then 5 else 6
  let initial : InteractionState := {G := G}
  have d := sparseTrace_weighted_dispatch r n m T child ε G S ω
  simp only [hs, if_true] at d
  change (f^[ticks] initial).machine.pc = 6 ∧ (f^[ticks] initial).work = ticks ∧
    (f^[ticks] initial).done = false ∧ (f^[ticks] initial).machine.halted = false ∧
    (f^[ticks] initial).G = G ∧ (f^[ticks] initial).outputs = [] ∧
    (f^[ticks] initial).machine.nm = (fun _ => 0) ∧ (f^[ticks] initial).machine.rm = (fun _ => 0) ∧
    (f^[ticks] initial).machine.nr 32 = n ∧ (f^[ticks] initial).machine.nr 25 = m at d
  refine ⟨(1+25*G.length)+11+ticks, ?_⟩
  change WeightedExactReady n m (f^[(1+25*G.length)+11+ticks] initial) ∧
    (f^[(1+25*G.length)+11+ticks] initial).outputs = [] ∧
    (f^[(1+25*G.length)+11+ticks] initial).work ≤ 18+25*G.length
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  generalize f^[ticks] initial = a at d ⊢
  obtain ⟨haPc, haWork, haDone, haHalt, haG, haOut, haNM, _, _, _⟩ := d
  have setup := sparseTrace_weighted_exact_setup r n m T child ε G S ω a haPc haHalt haDone
  change (f^[11] a).machine.pc = 17 ∧ (f^[11] a).work = a.work+11 ∧
    (f^[11] a).machine.halted = false ∧ (f^[11] a).done = false ∧
    (f^[11] a).machine.nr 0 = 0 ∧ (f^[11] a).machine.nr 1 = 1 ∧
    (f^[11] a).machine.nr 2 = 3*m+1 ∧ (f^[11] a).machine.nr 41 = G.length ∧
    (f^[11] a).machine.nr 48 = 3 ∧ (f^[11] a).machine.nr 49 = 1 ∧
    (f^[11] a).machine.nr 50 = 0 ∧ (f^[11] a).machine.nm = a.machine.nm ∧
    (f^[11] a).machine.rm = a.machine.rm ∧ (f^[11] a).outputs = a.outputs ∧
    (f^[11] a).G = a.G ∧ (f^[11] a).history = a.history at setup
  generalize f^[11] a = b at setup ⊢
  obtain ⟨hbPc,hbWork,hbLive,hbActive,h0,h1,hbase,hend,hnat,hreal,hidx,hnm,_,hout,hgraph,_⟩ := setup
  have hmem := hnm.trans haNM
  have hb : WeightedExactScan m G 0 b := by
    refine ⟨hbPc,hbLive,hbActive,h0,h1,hbase,hend,by simpa,by simpa,hidx,?_,?_⟩
    · simp [readOutput,hmem]
    · simp [WeightedPackedIndex,hmem]
  obtain ⟨hready,hw,ho⟩ :=
    weighted_exact_scan_to_yield r n m T child ε G S ω b hb hG hcap (hgraph.trans haG)
  have hticks : ticks ≤ 6 := by dsimp [ticks]; split <;> decide
  refine ⟨hready,ho.trans (hout.trans haOut),?_⟩
  have hfwork : (f^[1+25*G.length] b).work = b.work+25*G.length+1 := hw
  omega

theorem weighted_exact_trace (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hs : n = 0 ∨ m ≤ n)
    (hG : ValidGraph n G) (hcap : G.length ≤ m) :
    ∃ (k : ℕ) (first : Snapshot) (rest : List Snapshot),
      let s := interaction (unweightedSchedulerProgram child) n m r T ε G false S ω k
      s.done = true ∧ s.outputs = first::rest ∧ first.work ≤ 100*(n+m+1) ∧
      ∀ j o, s.outputs[j]? = some o →
        ValidGraph n o.G ∧ o.G.length ≤ m ∧ o.H.Perm o.G ∧
        o.work ≤ first.work+100*(j+1) := by
  let f := onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω
  let initial : InteractionState := {G := G}
  obtain ⟨i, hi, hiOut, hiWork⟩ :=
    weighted_exact_initialize r n m T child ε G S ω hs hG hcap
  let t := f^[i] initial
  let first : Snapshot := ⟨t.G, readOutput t.machine, t.work+1⟩
  have htOut : t.outputs = [] := hiOut
  have htWork : t.work ≤ 18+25*G.length := hiWork
  have hnone : WeightedExactFrames n m t.work t.outputs := by
    intro j o h
    simp [htOut] at h
  obtain ⟨j, tail, hdone, hout, hframes⟩ :=
    weighted_exact_finish r n m T child ε G S ω t.work T t hi (by omega) (by omega) hnone
  have hOut : (f^[j] t).outputs = first::tail := by
    change (f^[j] t).outputs = _ at hout
    rw [hout, htOut]
    rfl
  refine ⟨j+i, first, tail, ?_⟩
  change (f^[j+i] initial).done = true ∧ (f^[j+i] initial).outputs = first::tail ∧
    first.work ≤ 100*(n+m+1) ∧ ∀ p o, (f^[j+i] initial).outputs[p]? = some o →
      ValidGraph n o.G ∧ o.G.length ≤ m ∧ o.H.Perm o.G ∧ o.work ≤ first.work+100*(p+1)
  rw [Function.iterate_add_apply]
  refine ⟨hdone,hOut,?_,?_⟩
  · change t.work+1 ≤ 100*(n+m+1)
    omega
  · intro p o he
    obtain ⟨hv,hc,hp,hw⟩ := hframes p o he
    refine ⟨hv,hc,hp,?_⟩
    change o.work ≤ t.work+1+100*(p+1)
    omega

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  ∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hs : n = 0 ∨ m ≤ n)
    (hG : ValidGraph n G) (hcap : G.length ≤ m),
    ∃ (k : ℕ) (first : Snapshot) (rest : List Snapshot),
      let s := interaction (unweightedSchedulerProgram child) n m r T ε G false S ω k
      s.done = true ∧ s.outputs = first::rest ∧ first.work ≤ 100*(n+m+1) ∧
      ∀ j o, s.outputs[j]? = some o →
        ValidGraph n o.G ∧ o.G.length ≤ m ∧ o.H.Perm o.G ∧
        o.work ≤ first.work+100*(j+1) := @weighted_exact_trace

#print axioms solution
