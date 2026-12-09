-- Prove2me | solution 1 for DynApproxIdx.Main.online_fifo_controller
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:54:54.915523+00:00
-- url     : https://prove2.me/submissions/d925859b-6658-422b-aa08-abf317ffef27

import Definitions.hex_3e.hex_88.Def_DynApproxIdx_Main_OnlineReplayController
import Theorems.hex_a4.hex_23.Thm_DynApproxIdx_Main_deferred_fifo_rounds
import Theorems.hex_ff.hex_4d.Thm_DynApproxIdx_Main_materialize_phase_edit_log

open DynApproxIdx.Main

private theorem nextLen (T : List ℕ) (o : Op) : TextScan.nextLength T.length o = (o.apply T).length := by
  cases o with
  | qry q pat => rfl
  | del p =>
    by_cases h : p<T.length
    · simp [TextScan.nextLength,Op.apply,h,List.length_eraseIdx_of_lt h]
    · simp [TextScan.nextLength,Op.apply,h,List.eraseIdx_of_length_le (by omega : T.length≤p)]
  | ins p x => simp [TextScan.nextLength,Op.apply]; omega

private theorem textNext {σ : List Op} {i : ℕ} {o : Op} (ho : σ[i]? = some o) :
    textAt σ (i+1) = o.apply (textAt σ i) := by
  obtain ⟨hl,he⟩ := List.getElem?_eq_some_iff.mp ho
  rw [textAt,List.take_succ_eq_append_getElem hl,List.foldl_append]
  exact he ▸ rfl

private theorem sizePositive (k : ℕ) (σ : List Op) (v : ℕ) :
    0 < phaseLength (prefixSize k σ v) := by
  have hp : 0 < 2^k := pow_pos (by decide) _
  have hs : 2^k ≤ prefixSize k σ v := le_max_right _ _
  unfold phaseLength
  omega

private theorem logPush (old : List Op) (T : List ℕ) (o : Op) :
    (releasedEdit (some o)++old).reverse.foldl (fun t a => a.apply t) T =
    o.apply (old.reverse.foldl (fun t a => a.apply t) T) := by
  cases o <;> simp [releasedEdit,Op.apply,List.foldl_append]

private theorem advances (k cap : ℕ) (σ : List Op) (i : ℕ) (o : Op) (ho : σ[i]?=some o) :
    onlineReplay k cap σ (i+1) = replayTransition k cap (onlineReplay k cap σ i) o := by
  obtain ⟨hl,he⟩ := List.getElem?_eq_some_iff.mp ho
  simp [onlineReplay,List.take_succ_eq_append_getElem hl,List.foldl_append,he]

private theorem liveAppend (k : ℕ) (σ : List Op) (u v i : ℕ) (o : Op)
    (hu : u ≤ v) (hv : v ≤ i) (ho : σ[i]? = some o) :
    copyScript k σ u v (i-u) ++ [o] = copyScript k σ u v ((i+1)-u) := by
  have ha : (i+1)-u = (i-u)+1 := by omega
  have hb : u+(i-u)=i := by omega
  rw [ha,copyScript,hb,ho]
  cases o <;> simp [keepsOp,hv]

private theorem logIssued (k : ℕ) (σ : List Op) (u cap r pivot : ℕ) (hb : u+r ≤ pivot) :
    (replayQueues k σ u cap r).1 ++ (replayQueues k σ u cap r).2 = copyScript k σ u pivot r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hlt : ¬ pivot ≤ u+r := by omega
    specialize ih (by omega)
    simp only [replayQueues,List.append_assoc,List.take_append_drop]
    rw [← List.append_assoc,ih,copyScript]
    cases h : σ[u+r]? with
    | none => simp [releasedEdit]
    | some op => cases op <;> simp [releasedEdit,keepsOp,hlt]

private theorem bgIssued {k cap i u v : ℕ} {σ : List Op} {s : ReplayController} {g : ReplayGhost}
    (h : ControllerMatches k σ cap i u v s g) {o : Op} (ho : σ[i]? = some o) :
    g.background ++ s.issue k cap o = (replayQueues k σ v cap ((i-v)+1)).1 := by
  let r := i-v
  have hind : v+(i-v)=i := by have := h.started; omega
  have hf : s.quota cap = phaseService k σ v cap (i-v) := by
    simp [ReplayController.quota,phaseService,h.age,h.baseSize]
  have hi := (deferred_fifo_rounds k σ v cap (i-v)).2.2.2.1
  rw [hi]
  rw [h.background]
  congr 1
  unfold ReplayController.issue
  rw [hf,h.queue,h.frozen,hind,ho]
  split <;> rename_i hh
  · simp [hh,DeferredQueue.issue,DeferredQueue.fromSnapshot,snapshotBatch]
  · rfl

private theorem rotateDistinct {s : ReplayRoles} (h : s.distinct) : s.rotate.distinct :=
  ⟨h.2.1,h.2.2,h.1⟩

private theorem baseMatch (k cap : ℕ) (σ : List Op) :
    ControllerMatches k σ cap 0 0 0 (replayInitial k).1 (replayInitial k).2 := by
  have hview : (FrozenTask.mk [] []).view = [] := (materialize_phase_edit_log [] []).1
  refine ⟨le_rfl,le_rfl,sizePositive k σ 0,by change (0 : Fin 3) ≠ 1 ∧ (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 0; decide,?_,?_,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  · exact hview
  · simp [replayInitial,ReplayController.initial,prefixSize,textAt]
  · exact hview

private theorem matchAfter {k cap i u v : ℕ} {σ : List Op} {s : ReplayController} {g : ReplayGhost}
    (h : ControllerMatches k σ cap i u v s g) (hs : phaseStarts k σ i = (u,v))
    {o : Op} (ho : σ[i]? = some o)
    (flush : ∀ u ≤ σ.length,
      let q := phaseLength (prefixSize k σ u)
      replayQueues k σ u cap q = (copyScript k σ u (u+q) q,[])) :
    let new := replayTransition k cap (s,g) o
    let ns := phaseStarts k σ (i+1)
    ControllerMatches k σ cap (i+1) ns.1 ns.2 new.1 new.2 := by
  let q := phaseLength (prefixSize k σ v)
  have hv := h.started
  have hprev : i-v < q := h.beforeEnd
  have hind : v+(i-v)=i := by omega
  have hinc : (i+1)-v=(i-v)+1 := by omega
  have hround : s.switches = decide (v+q ≤ i+1) := by
    simp only [ReplayController.switches,h.age,h.baseSize]
    congr 1
    change (q ≤ i-v+1) = _
    apply propext; omega
  have htext := textNext ho
  have hn : TextScan.nextLength s.textLength o = (textAt σ (i+1)).length := by
    rw [h.textLength,nextLen,← htext]
  have hlog : (releasedEdit (some o)++s.logRev).reverse.foldl (fun t a => a.apply t) s.frozen.view =
      textAt σ (i+1) := by rw [logPush,h.logMeaning,htext]
  have hfrozen : (FrozenTask.mk s.frozen.view (releasedEdit (some o)++s.logRev)).view = textAt σ (i+1) :=
    (materialize_phase_edit_log _ _).1.trans hlog
  have hemit := bgIssued h ho
  have hquota : s.quota cap = phaseService k σ v cap (i-v) := by
    simp only [ReplayController.quota,phaseService,h.age,h.baseSize]
  by_cases hb : v+q ≤ i+1
  · have hq : (i-v)+1=q := by omega
    have hend : v+q=i+1 := by omega
    have hs' : phaseStarts k σ (i+1) = (v,i+1) := by
      simpa only [phaseStarts,hs] using
        (if_pos hb : (if v+q ≤ i+1 then (v,i+1) else (u,v)) = _)
    have hsw : s.switches = true := by simp [hround,hb]
    have fl := flush v (hv.trans (List.getElem?_eq_some_iff.mp ho).choose.le)
    have hdone : g.background++s.issue k cap o = copyScript k σ v (i+1) ((i+1)-v) := by
      change replayQueues k σ v cap q = (copyScript k σ v (v+q) q,[]) at fl
      rw [hemit,hq,fl,hend,hinc,hq]
    simp only [hs',replayTransition,ReplayController.advance,hsw,if_true]
    refine ⟨by omega,le_rfl,?_,rotateDistinct h.distinct,hfrozen,?_,hn,hn,hfrozen,?_,?_,hdone,?_⟩
    · simpa only [Nat.sub_self] using sizePositive k σ (i+1)
    · simp only [prefixSize,hn]
    · simp
    · simp [deferredQueue]
    · simp [replayQueues]
  · have hs' : phaseStarts k σ (i+1) = (u,v) := by
      simpa only [phaseStarts,hs] using
        (if_neg hb : (if v+q ≤ i+1 then (v,i+1) else (u,v)) = _)
    have hsw : s.switches = false := by simp [hround,hb]
    simp only [hs',replayTransition,ReplayController.advance,hsw,Bool.false_eq_true,if_false]
    refine ⟨h.ordered,by omega,?_,h.distinct,h.frozen,h.baseSize,h.baseLength,hn,hlog,?_,?_,?_,?_⟩
    · change (i+1)-v < q
      omega
    · rw [h.age,hinc]
    · rw [hinc,deferredQueue,h.queue,hquota,hind,ho]
      rw [h.baseSize,h.baseLength]
      rfl
    · exact h.live ▸ liveAppend k σ u v i o h.ordered hv ho
    · simpa [hinc] using hemit

private theorem allRounds (k cap : ℕ) (σ : List Op)
    (flush : ∀ u ≤ σ.length, let q := phaseLength (prefixSize k σ u)
      replayQueues k σ u cap q = (copyScript k σ u (u+q) q,[])) (i : ℕ) (hi : i ≤ σ.length) :
    let st := onlineReplay k cap σ i
    let v := phaseStarts k σ i
    ControllerMatches k σ cap i v.1 v.2 st.1 st.2 := by
  induction i with
  | zero => exact baseMatch k cap σ
  | succ i ih =>
    have hlt : i < σ.length := by omega
    have ho := List.getElem?_eq_getElem hlt
    rw [advances k cap σ i σ[i] ho]
    exact matchAfter (ih hlt.le) (Prod.mk.eta ▸ rfl) ho flush

theorem solution (k cap : ℕ) (σ : List Op)
    (flush : ∀ u ≤ σ.length,
      let q := phaseLength (prefixSize k σ u)
      replayQueues k σ u cap q = (copyScript k σ u (u+q) q,[]))
    (i : ℕ) (hi : i ≤ σ.length) :
    let st := onlineReplay k cap σ i
    let boundaries := phaseStarts k σ i
    ControllerMatches k σ cap i boundaries.1 boundaries.2 st.1 st.2 ∧
    ∀ o, σ[i]? = some o →
      st.2.live++[o] = (liveScript k σ (i+1)).history ∧
      ∃ remaining, (st.2.background++st.1.issue k cap o)++remaining =
        (backgroundScript k σ (i+1)).history := by
  have h := allRounds k cap σ flush i hi
  refine ⟨h,?_⟩
  intro o ho
  let u := (phaseStarts k σ i).1
  let v := (phaseStarts k σ i).2
  have huv := h.ordered
  have hv := h.started
  constructor
  · change (onlineReplay k cap σ i).2.live ++ [o] = copyScript k σ u v ((i+1)-u)
    rw [h.live]
    exact liveAppend k σ u v i o huv hv ho
  · refine ⟨(replayQueues k σ v cap ((i-v)+1)).2,?_⟩
    rw [bgIssued h ho]
    change (replayQueues k σ v cap ((i-v)+1)).1 ++ _ = copyScript k σ v (i+1) ((i+1)-v)
    have hinc : (i+1)-v = (i-v)+1 := by change v ≤ i at hv; omega
    rw [hinc]
    exact logIssued k σ v cap ((i-v)+1) (i+1) (by change v ≤ i at hv; omega)
