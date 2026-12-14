-- Prove2me | Definitions.hex_62.hex_86.Def_DSubmissionCubeDelayedProofs2
-- name    : DSubmissionCubeDelayedProofs2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:36:04.138621+00:00
-- url     : https://prove2.me/theorems/628615f6-bc61-55f8-acca-e9b1f30f1ea7
-- title:
--   D module Submission.Cube.DelayedProofs
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_36.hex_a7.Def_DSubmissionCubeDelayed2
import Mathlib.Tactic.Abel
import Definitions.hex_bd.hex_40.Def_DSubmissionCubeAlgebra2
import Definitions.hex_40.hex_8d.Def_DSubmissionCubeSchedule2

set_option autoImplicit false

/-! # Proofs for `Cube.Delayed`: the cached machine simulates the sequential schedule

The simulation is proved for a *concrete* machine `cstep` over arbitrary value types
(stage value functions `prep`, `mix`, `add`, `fin`, a row decode `dR` and an accumulator
decode `fA`), with shape predicates carried along the trace. The abstract
`Delayed.step` is the instance `add = (+)`, `fin r a = r + finish a`
(`delayed_eq'`). The RAM event loop (`Cube.LoopProofs`) uses the concrete version
directly, together with the per-event preconditions `cache_used` and `acc_used`.

Invariant after the prefix `take n` (`Inv`), at every vertex `v`:
* `x v = dR (rows v) + fA (acc v)` if `v` is inside an incoming run (`inRun`),
  `x v = dR (rows v)` otherwise;
* `cache v = prep (rows v)` if the last event at `v` was outgoing;
* `PR (rows v)`, and `PA (acc v)` inside an incoming run. -/

namespace Cube.DelayedProofs
open Cube.Algebra Cube.Schedule Cube.Delayed

variable {V E Rc Cc Ac M : Type*} [DecidableEq V]

/-- Concrete stage value functions. -/
structure CStages (Rc Cc Ac E : Type*) where
  prep : Rc → Cc
  mix : E → Cc → Ac
  add : Ac → Ac → Ac
  fin : Rc → Ac → Rc

/-- The concrete cached and delayed machine (the RAM `stepVal` on decoded tapes). -/
def cstep (σ : CStages Rc Cc Ac E) (s : St V Rc Cc Ac) (ev : Ev V E) : St V Rc Cc Ac :=
  let c := if ev.srcStart then σ.prep (s.rows ev.src) else s.cache ev.src
  let o := σ.mix ev.op c
  let a := if ev.dstStart then o else σ.add (s.acc ev.dst) o
  { rows := if ev.dstEnd then Function.update s.rows ev.dst (σ.fin (s.rows ev.dst) a)
      else s.rows
    cache := Function.update s.cache ev.src c
    acc := Function.update s.acc ev.dst a }

/-- Orientation of an event at a vertex. -/
def ori (v : V) (x : Ev V E) : Option Bool :=
  if x.src = v then some true else if x.dst = v then some false else none

def lastAt (evs : List (Ev V E)) (n : ℕ) (v : V) : Option Bool :=
  ((evs.take n).filterMap (ori v)).getLast?

def nextAt (evs : List (Ev V E)) (n : ℕ) (v : V) : Option Bool :=
  ((evs.drop n).filterMap (ori v)).head?

/-- `v` is inside an open incoming run after the prefix `take n`. -/
abbrev inRun (evs : List (Ev V E)) (n : ℕ) (v : V) : Prop :=
  lastAt evs n v = some false ∧ nextAt evs n v = some false

theorem flagsOK_iff (evs : List (Ev V E)) (hf : FlagsOK evs) (n : ℕ) (h : n < evs.length) :
    evs[n].src ≠ evs[n].dst ∧
    evs[n].srcStart = decide (lastAt evs n evs[n].src ≠ some true) ∧
    evs[n].dstStart = decide (lastAt evs n evs[n].dst ≠ some false) ∧
    evs[n].dstEnd = decide (nextAt evs (n + 1) evs[n].dst ≠ some false) :=
  hf n h

theorem flagsOK_of (evs : List (Ev V E)) (hf : ∀ n (h : n < evs.length),
    evs[n].src ≠ evs[n].dst ∧
    evs[n].srcStart = decide (lastAt evs n evs[n].src ≠ some true) ∧
    evs[n].dstStart = decide (lastAt evs n evs[n].dst ≠ some false) ∧
    evs[n].dstEnd = decide (nextAt evs (n + 1) evs[n].dst ≠ some false)) : FlagsOK evs :=
  hf

theorem lastAt_succ (evs : List (Ev V E)) (n : ℕ) (h : n < evs.length) (v : V) :
    lastAt evs (n + 1) v = (ori v evs[n]).or (lastAt evs n v) := by
  unfold lastAt
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.filterMap_append, List.getLast?_append]
  cases hv : ori v evs[n] <;> simp [hv]

theorem nextAt_of_lt (evs : List (Ev V E)) (n : ℕ) (h : n < evs.length) (v : V) :
    nextAt evs n v = (ori v evs[n]).or (nextAt evs (n + 1) v) := by
  unfold nextAt
  rw [List.drop_eq_getElem_cons h, List.filterMap_cons]
  cases hv : ori v evs[n] <;> simp

theorem lastAt_zero (evs : List (Ev V E)) (v : V) : lastAt evs 0 v = none := by
  simp [lastAt]

theorem nextAt_length (evs : List (Ev V E)) (v : V) : nextAt evs evs.length v = none := by
  simp [nextAt]

section Sim

variable (σ : CStages Rc Cc Ac E) [AddCommGroup M] (dR : Rc → M) (fA : Ac → M)
  (apply : E → M → M) (PR : Rc → Prop) (PA : Ac → Prop)

/-- The simulation invariant after the prefix `take n`. -/
structure Inv (evs : List (Ev V E)) (n : ℕ) (s : St V Rc Cc Ac) (x : V → M) : Prop where
  val : ∀ v, x v = if inRun evs n v then dR (s.rows v) + fA (s.acc v) else dR (s.rows v)
  cache : ∀ v, lastAt evs n v = some true → s.cache v = σ.prep (s.rows v)
  rows : ∀ v, PR (s.rows v)
  acc : ∀ v, inRun evs n v → PA (s.acc v)

/-- Closure hypotheses of the stage values. -/
structure Closed : Prop where
  fin : ∀ r a, PR r → PA a → dR (σ.fin r a) = dR r + fA a
  add : ∀ u v, PA u → PA v → fA (σ.add u v) = fA u + fA v
  comp : ∀ e r, PR r → fA (σ.mix e (σ.prep r)) = apply e (dR r)
  mixOK : ∀ e r, PR r → PA (σ.mix e (σ.prep r))
  addOK : ∀ u v, PA u → PA v → PA (σ.add u v)
  finOK : ∀ r a, PR r → PA a → PR (σ.fin r a)

variable {σ dR fA apply PR PA}

/-- The cache value the event uses is the preparation of the current source row. -/
theorem cache_used {evs : List (Ev V E)} (hf : FlagsOK evs) {n : ℕ} (h : n < evs.length)
    {s : St V Rc Cc Ac} {x : V → M} (hI : Inv σ dR fA PR PA evs n s x) :
    (if evs[n].srcStart then σ.prep (s.rows evs[n].src) else s.cache evs[n].src) =
      σ.prep (s.rows evs[n].src) := by
  obtain ⟨-, hs, -, -⟩ := flagsOK_iff evs hf n h
  split_ifs with hb
  · rfl
  · rw [hs] at hb
    exact hI.cache _ (by simpa using hb)

/-- The accumulator the event extends satisfies `PA`. -/
theorem acc_used {evs : List (Ev V E)} (hf : FlagsOK evs) {n : ℕ} (h : n < evs.length)
    {s : St V Rc Cc Ac} {x : V → M} (hI : Inv σ dR fA PR PA evs n s x)
    (hd : evs[n].dstStart = false) : PA (s.acc evs[n].dst) := by
  obtain ⟨hne, -, hds, -⟩ := flagsOK_iff evs hf n h
  rw [hds] at hd
  refine hI.acc _ ⟨by simpa using hd, ?_⟩
  rw [nextAt_of_lt evs n h]
  simp [ori, hne]

/-- The new accumulator of an event satisfies `PA`. -/
theorem acc_new (hc : Closed σ dR fA apply PR PA) {evs : List (Ev V E)} (hf : FlagsOK evs)
    {n : ℕ} (h : n < evs.length) {s : St V Rc Cc Ac} {x : V → M}
    (hI : Inv σ dR fA PR PA evs n s x) :
    PA (if evs[n].dstStart then σ.mix evs[n].op (σ.prep (s.rows evs[n].src))
      else σ.add (s.acc evs[n].dst) (σ.mix evs[n].op (σ.prep (s.rows evs[n].src)))) := by
  split_ifs with hb
  · exact hc.mixOK _ _ (hI.rows _)
  · exact hc.addOK _ _ (acc_used hf h hI (by simpa using hb)) (hc.mixOK _ _ (hI.rows _))

theorem inv_step (hc : Closed σ dR fA apply PR PA) {evs : List (Ev V E)} (hf : FlagsOK evs)
    {n : ℕ} (h : n < evs.length) {s : St V Rc Cc Ac} {x : V → M}
    (hI : Inv σ dR fA PR PA evs n s x) :
    Inv σ dR fA PR PA evs (n + 1) (cstep σ s evs[n]) (seqStep apply x evs[n]) := by
  obtain ⟨hne, hss, hds, hde⟩ := flagsOK_iff evs hf n h
  have hcu := cache_used hf h hI
  set ev := evs[n] with hev
  -- source facts
  have hsrcRun : ¬ inRun evs n ev.src := by
    rintro ⟨-, h2⟩
    rw [nextAt_of_lt evs n h] at h2
    simp [ori, ← hev] at h2
  have hxs : x ev.src = dR (s.rows ev.src) := by rw [hI.val, if_neg hsrcRun]
  have hPRs : PR (s.rows ev.src) := hI.rows _
  set c := if ev.srcStart then σ.prep (s.rows ev.src) else s.cache ev.src with hcdef
  set o := σ.mix ev.op c with hodef
  set a := if ev.dstStart then o else σ.add (s.acc ev.dst) o with hadef
  have hoc : o = σ.mix ev.op (σ.prep (s.rows ev.src)) := by rw [hodef, hcu]
  -- destination facts
  have hdstRun : inRun evs n ev.dst ↔ ev.dstStart = false := by
    rw [hds]
    constructor
    · rintro ⟨h1, -⟩; simp [h1]
    · intro h1
      refine ⟨by simpa using h1, ?_⟩
      rw [nextAt_of_lt evs n h]
      simp [ori, ← hev, hne]
  have hPA : PA a := by
    rw [hadef]
    split_ifs with hb
    · rw [hoc]; exact hc.mixOK _ _ hPRs
    · exact hc.addOK _ _ (hI.acc _ (hdstRun.2 (by simpa using hb))) (by rw [hoc]; exact hc.mixOK _ _ hPRs)
  have hfa : fA a = (if ev.dstStart then 0 else fA (s.acc ev.dst)) + apply ev.op (dR (s.rows ev.src)) := by
    rw [hadef]
    split_ifs with hb
    · rw [zero_add, hoc, hc.comp _ _ hPRs]
    · rw [hc.add _ _ (hI.acc _ (hdstRun.2 (by simpa using hb))) (by rw [hoc]; exact hc.mixOK _ _ hPRs),
        hoc, hc.comp _ _ hPRs]
  have hxd : x ev.dst = if ev.dstStart then dR (s.rows ev.dst) else dR (s.rows ev.dst) + fA (s.acc ev.dst) := by
    rw [hI.val]
    by_cases hb : ev.dstStart
    · rw [if_pos hb, if_neg (fun hr => by simp [hdstRun.1 hr] at hb)]
    · rw [if_neg hb, if_pos (hdstRun.2 (by simpa using hb))]
  have hdstAfter : inRun evs (n + 1) ev.dst ↔ ev.dstEnd = false := by
    rw [hde]
    unfold inRun
    rw [lastAt_succ evs n h]
    simp [ori, ← hev, hne]
  have hsrcAfter : ¬ inRun evs (n + 1) ev.src := by
    rintro ⟨h1, -⟩
    rw [lastAt_succ evs n h] at h1
    simp [ori, ← hev] at h1
  have hother (v : V) (h1 : v ≠ ev.src) (h2 : v ≠ ev.dst) :
      lastAt evs (n + 1) v = lastAt evs n v ∧ (inRun evs (n + 1) v ↔ inRun evs n v) := by
    have ho : ori v ev = none := by
      simp [ori, Ne.symm h1, Ne.symm h2]
    have hl : lastAt evs (n + 1) v = lastAt evs n v := by rw [lastAt_succ evs n h, ← hev, ho]; rfl
    refine ⟨hl, ?_⟩
    unfold inRun
    rw [hl, nextAt_of_lt evs n h v, ← hev, ho]
    rfl
  -- the new state, componentwise
  have hrows (v : V) : (cstep σ s ev).rows v =
      if v = ev.dst ∧ ev.dstEnd = true then σ.fin (s.rows ev.dst) a else s.rows v := by
    simp only [cstep, ← hcdef, ← hodef, ← hadef]
    by_cases he : ev.dstEnd
    · by_cases hv : v = ev.dst
      · subst hv; simp [he]
      · simp [he, hv]
    · simp [he]
  have hcache (v : V) : (cstep σ s ev).cache v = if v = ev.src then c else s.cache v := by
    simp only [cstep, ← hcdef]
    by_cases hv : v = ev.src
    · subst hv; simp
    · simp [hv]
  have hacc (v : V) : (cstep σ s ev).acc v = if v = ev.dst then a else s.acc v := by
    simp only [cstep, ← hcdef, ← hodef, ← hadef]
    by_cases hv : v = ev.dst
    · subst hv; simp
    · simp [hv]
  have hseq (v : V) : seqStep apply x ev v =
      if v = ev.dst then x ev.dst + apply ev.op (x ev.src) else x v := by
    unfold seqStep
    by_cases hv : v = ev.dst
    · subst hv; simp
    · simp [hv]
  refine ⟨fun v => ?_, fun v hv => ?_, fun v => ?_, fun v hv => ?_⟩
  · -- values
    rw [hseq, hrows, hacc]
    by_cases hvd : v = ev.dst
    · subst hvd
      simp only [if_true, true_and]
      rw [hxd, hxs]
      by_cases he : ev.dstEnd
      · have hnr : ¬ inRun evs (n + 1) ev.dst := fun hr => by simp [hdstAfter.1 hr] at he
        rw [if_neg hnr, if_pos he, hc.fin _ _ (hI.rows _) hPA, hfa]
        split_ifs <;> abel
      · have hr : inRun evs (n + 1) ev.dst := hdstAfter.2 (by simpa using he)
        rw [if_pos hr, if_neg he, hfa]
        split_ifs <;> abel
    · have hvd' : ¬ (v = ev.dst ∧ ev.dstEnd = true) := fun h' => hvd h'.1
      rw [if_neg hvd, if_neg hvd', if_neg hvd]
      by_cases hvs : v = ev.src
      · subst hvs; rw [hxs, if_neg hsrcAfter]
      · rw [hI.val]
        exact if_congr (hother v hvs hvd).2.symm rfl rfl
  · -- caches
    rw [hcache, hrows]
    by_cases hvs : v = ev.src
    · subst hvs
      have : ¬ (ev.src = ev.dst ∧ ev.dstEnd = true) := fun h' => hne h'.1
      rw [if_pos rfl, if_neg this]; exact hcu
    · rw [if_neg hvs]
      by_cases hvd : v = ev.dst
      · subst hvd
        have ho : ori ev.dst ev = some false := by simp [ori, hne]
        rw [lastAt_succ evs n h, ← hev, ho] at hv
        simp at hv
      · have : ¬ (v = ev.dst ∧ ev.dstEnd = true) := fun h' => hvd h'.1
        rw [if_neg this]
        exact hI.cache v ((hother v hvs hvd).1 ▸ hv)
  · -- row predicate
    rw [hrows]
    split_ifs
    · exact hc.finOK _ _ (hI.rows _) hPA
    · exact hI.rows _
  · -- accumulator predicate
    rw [hacc]
    by_cases hvd : v = ev.dst
    · rw [if_pos hvd]; exact hPA
    · rw [if_neg hvd]
      by_cases hvs : v = ev.src
      · subst hvs; exact absurd hv hsrcAfter
      · exact hI.acc v ((hother v hvs hvd).2.1 hv)

theorem inv_zero (evs : List (Ev V E)) (s : St V Rc Cc Ac) (hR : ∀ v, PR (s.rows v)) :
    Inv σ dR fA PR PA evs 0 s (fun v => dR (s.rows v)) := by
  refine ⟨fun v => ?_, fun v hv => ?_, hR, fun v hv => ?_⟩
  · rw [if_neg]; rintro ⟨h1, -⟩; simp [lastAt_zero] at h1
  · simp [lastAt_zero] at hv
  · simp [inRun, lastAt_zero] at hv

/-- The invariant along every prefix of the trace. -/
theorem inv_prefix (hc : Closed σ dR fA apply PR PA) (evs : List (Ev V E)) (hf : FlagsOK evs)
    (s : St V Rc Cc Ac) (hR : ∀ v, PR (s.rows v)) (n : ℕ) (hn : n ≤ evs.length) :
    Inv σ dR fA PR PA evs n ((evs.take n).foldl (cstep σ) s)
      ((evs.take n).foldl (seqStep apply) (fun v => dR (s.rows v))) := by
  induction n with
  | zero => simpa using inv_zero (σ := σ) (fA := fA) (PA := PA) evs s hR
  | succ n ih =>
    have h : n < evs.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem h]
    simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact inv_step hc hf h (ih (by omega))

/-- The concrete simulation theorem. -/
theorem cdelayed_eq (hc : Closed σ dR fA apply PR PA) (evs : List (Ev V E)) (hf : FlagsOK evs)
    (s : St V Rc Cc Ac) (hR : ∀ v, PR (s.rows v)) (v : V) :
    dR ((evs.foldl (cstep σ) s).rows v) = evs.foldl (seqStep apply) (fun v => dR (s.rows v)) v := by
  have hI := inv_prefix hc evs hf s hR evs.length le_rfl
  rw [List.take_length] at hI
  rw [hI.val, if_neg]
  rintro ⟨-, h2⟩
  simp [nextAt_length] at h2

end Sim

/-! ## The abstract statements of `Cube.Delayed` -/

section Abstract

variable {Row Cache Acc : Type*} [AddCommGroup Row] [AddCommGroup Acc]

/-- `Delayed.step` is the concrete machine with `add = (+)` and `fin r a = r + finish a`. -/
def toC (σ : Stages Row Cache Acc E) : CStages Row Cache Acc E :=
  ⟨σ.prep, σ.contrib, (· + ·), fun r a => r + σ.finish a⟩

theorem step_eq_cstep (σ : Stages Row Cache Acc E) (s : St V Row Cache Acc) (ev : Ev V E) :
    step σ s ev = cstep (toC σ) s ev := by
  unfold step cstep toC
  by_cases hd : ev.dstStart <;> simp [hd]

theorem foldl_step_eq (σ : Stages Row Cache Acc E) (evs : List (Ev V E)) (s : St V Row Cache Acc) :
    evs.foldl (step σ) s = evs.foldl (cstep (toC σ)) s := by
  induction evs generalizing s with
  | nil => rfl
  | cons e es ih => simp only [List.foldl_cons]; rw [step_eq_cstep, ih]

/-- `Cube.Delayed.delayed_eq`, proved. -/
theorem delayed_eq' (σ : Stages Row Cache Acc E) (apply : E → Row → Row)
    (hcomp : ∀ e r, σ.finish (σ.contrib e (σ.prep r)) = apply e r)
    (evs : List (Ev V E)) (hf : FlagsOK evs) (s : St V Row Cache Acc) :
    (evs.foldl (step σ) s).rows = evs.foldl (seqStep apply) s.rows := by
  funext v
  rw [foldl_step_eq]
  have hc : Closed (toC σ) id σ.finish apply (fun _ => True) (fun _ => True) :=
    ⟨fun r a _ _ => rfl, fun u v _ _ => map_add _ _ _, fun e r _ => hcomp e r, fun _ _ _ => trivial,
      fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  exact cdelayed_eq hc evs hf s (fun _ => trivial) v

end Abstract

/-! ## The cube events satisfy `FlagsOK` -/

theorem edge_src_ne_dst {m : ℕ} (e : Edge (Fin m)) (hv : e.Valid) : e.src ≠ e.dst := by
  unfold Edge.Valid at hv
  unfold Edge.dst
  cases hu : e.up
  · rw [hu] at hv
    simp only [Bool.false_eq_true, if_false] at hv ⊢
    intro h
    have : e.sym ∈ e.src.erase e.sym := h ▸ hv
    simp at this
  · rw [hu] at hv
    simp only [if_true] at hv ⊢
    intro h
    have : e.sym ∈ e.src := h ▸ Finset.mem_insert_self _ _
    exact hv this

theorem events_length {ι : Type*} [DecidableEq ι] (es : List (Edge ι)) :
    (events es).length = es.length := by
  simp [events]

theorem events_edge {ι : Type*} [DecidableEq ι] (es : List (Edge ι)) :
    (events es).map (·.edge) = es := by
  apply List.ext_getElem (by simp [events])
  intro n h1 h2
  simp [events, List.getElem_mapIdx]

theorem ofEvents_length {m : ℕ} {E : Type*} (op : Fin m → E) (es : List (Event (Fin m))) :
    (ofEvents op es).length = es.length := by
  simp [ofEvents]

theorem filterMap_ori_ofEvents {m : ℕ} {E : Type*} (op : Fin m → E) (es : List (Edge (Fin m)))
    (v : Finset (Fin m)) (k : ℕ) :
    ((ofEvents op (events es)).take k).filterMap (ori v) = (es.take k).filterMap (orient v) ∧
    ((ofEvents op (events es)).drop k).filterMap (ori v) = (es.drop k).filterMap (orient v) := by
  have hm : (ofEvents op (events es)) = (events es).map fun x =>
      (⟨x.edge.src, x.edge.dst, op x.edge.sym, x.srcStart, x.dstStart, x.dstEnd⟩ :
        Ev (Finset (Fin m)) E) := rfl
  have hfun : (ori v ∘ fun x : Event (Fin m) => (⟨x.edge.src, x.edge.dst, op x.edge.sym,
      x.srcStart, x.dstStart, x.dstEnd⟩ : Ev (Finset (Fin m)) E)) = (orient v ∘ (·.edge)) := by
    funext x; simp only [Function.comp_apply, ori, orient]
  have he := events_edge es
  constructor
  · rw [hm, ← List.map_take, List.filterMap_map, hfun, ← List.filterMap_map, List.map_take, he]
  · rw [hm, ← List.map_drop, List.filterMap_map, hfun, ← List.filterMap_map, List.map_drop, he]

/-- `Cube.Delayed.events_flagsOK`, proved (needs only validity, for `src ≠ dst`). -/
theorem events_flagsOK' {m : ℕ} {E : Type*} (op : Fin m → E) (es : List (Edge (Fin m)))
    (hv : ∀ e ∈ es, e.Valid) : FlagsOK (ofEvents op (events es)) := by
  refine flagsOK_of _ fun n h => ?_
  have hn : n < es.length := by simpa [ofEvents_length, events_length] using h
  have hget : (ofEvents op (events es))[n] =
      ⟨es[n].src, es[n].dst, op es[n].sym,
        decide (lastOrient es n es[n].src ≠ some true),
        decide (lastOrient es n es[n].dst ≠ some false),
        decide (nextOrient es n es[n].dst ≠ some false)⟩ := by
    simp [ofEvents, events, List.getElem_mapIdx]
  simp only [hget]
  refine ⟨edge_src_ne_dst _ (hv _ (List.getElem_mem hn)), ?_, ?_, ?_⟩
  · rw [lastAt, (filterMap_ori_ofEvents op es es[n].src n).1]; rfl
  · rw [lastAt, (filterMap_ori_ofEvents op es es[n].dst n).1]; rfl
  · rw [nextAt, (filterMap_ori_ofEvents op es es[n].dst (n + 1)).2]; rfl

/-- The sequential reference over the cube events is `runRows`. -/
theorem seq_events {m : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (Q : Fin m → R) (c : ℤ) (es : List (Edge (Fin m))) (x : Finset (Fin m) → M) :
    (ofEvents id (events es)).foldl (seqStep fun j r => c • (Q j • r)) x = runRows Q c es x := by
  have hm : (ofEvents id (events es)) = (events es).map fun x =>
      (⟨x.edge.src, x.edge.dst, x.edge.sym, x.srcStart, x.dstStart, x.dstEnd⟩ :
        Ev (Finset (Fin m)) (Fin m)) := rfl
  rw [hm, List.foldl_map]
  conv_rhs => rw [runRows, ← events_edge es, List.foldl_map]
  rfl

/-- `Cube.Delayed.delayed_pass`, proved. -/
theorem delayed_pass' {m : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {Cache Acc : Type*} [AddCommGroup Acc] (Q : Fin m → R) (c : ℤ)
    (σ : Stages M Cache Acc (Fin m))
    (hcomp : ∀ j r, σ.finish (σ.contrib j (σ.prep r)) = c • (Q j • r))
    (es : List (Edge (Fin m))) (hv : ∀ e ∈ es, e.Valid) (s : St (Finset (Fin m)) M Cache Acc) :
    ((ofEvents id (events es)).foldl (step σ) s).rows = runRows Q c es s.rows := by
  rw [delayed_eq' σ _ hcomp _ (events_flagsOK' id es hv), seq_events]

end Cube.DelayedProofs


