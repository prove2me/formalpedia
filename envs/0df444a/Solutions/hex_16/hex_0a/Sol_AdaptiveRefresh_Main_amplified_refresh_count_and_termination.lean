-- Prove2me | solution 1 for AdaptiveRefresh.Main.amplified_refresh_count_and_termination
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-10T01:15:18.102634+00:00
-- url     : https://prove2.me/submissions/248b8100-1682-4540-88ec-4b2f1b78ad72

import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
import Definitions.hex_c5.hex_e8.Def_AdaptiveRefresh_Main_ContinuousTapeLaw
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess
import Mathlib
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


namespace AdaptiveRefresh.Main

/-- The operation at a contraction, recorded without its random draws. A deletion
carries its original edge index, so the alphabet is finite even for arbitrary identities. -/
abbrev RefreshTranscriptOp (n m : ℕ) := Fin m ⊕ (Fin n × Bool)

/-- All pending samples have been executed at a transcript boundary. Each live
edge is tagged with the tape position of its last sample. -/
structure RefreshReplay where
  live : Graph
  tags : List (Edge × ℕ)
  next : ℕ

def RefreshReplay.initial (G : Graph) : RefreshReplay :=
  ⟨G, G.zipIdx, G.length⟩

def RefreshReplay.vertex {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length) : ℕ :=
  match op with
  | .inl k => G[k].u
  | .inr (v, _) => v

def RefreshReplay.isDegree {n m : ℕ} : RefreshTranscriptOp n m → Bool
  | .inl _ => false
  | .inr (_, counter) => !counter

def RefreshReplay.afterDeletion {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length)
    (s : RefreshReplay) : Graph :=
  match op with
  | .inl k => s.live.filter (fun e => e.id ≠ G[k].id)
  | .inr _ => s.live

def onVertex (u : ℕ) (e : Edge) : Bool := decide (e.u = u ∨ e.v = u)

/-- A contraction uses the next tape cell. Its sampling batch begins one cell later. -/
def RefreshReplay.step {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length)
    (s : RefreshReplay) : RefreshReplay :=
  let u := vertex G op
  let live := afterDeletion G op s
  let batch := incident live u
  ⟨live, s.tags.filter (fun e => !onVertex u e.1) ++ batch.zipIdx (s.next + 1),
    s.next + 1 + batch.length⟩

def RefreshReplay.coordinates (s : RefreshReplay) : Finset ℕ :=
  (s.tags.map Prod.snd).toFinset

def RefreshReplay.degreeBlock {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length)
    (s : RefreshReplay) : Finset ℕ :=
  (s.tags.filter (fun e => onVertex (vertex G op) e.1) |>.map Prod.snd).toFinset

def RefreshReplay.degreeBlocks {n : ℕ} (G : Graph) :
    List (RefreshTranscriptOp n G.length) → RefreshReplay → List (Finset ℕ)
  | [], _ => []
  | op :: ops, s =>
    let rest := degreeBlocks G ops (step G op s)
    if isDegree op then degreeBlock G op s :: rest else rest

open RefreshReplay

private theorem zipIdx_bounds {A : Type*} {xs : List A} {start : ℕ}
    {e : A × ℕ} (he : e ∈ xs.zipIdx start) :
    start ≤ e.2 ∧ e.2 < start + xs.length := by
  exact ⟨List.le_snd_of_mem_zipIdx he, by simpa [Nat.add_comm] using List.snd_lt_of_mem_zipIdx he⟩

private theorem coordinates_lt_iff (s : RefreshReplay) :
    (∀ k ∈ s.coordinates, k < s.next) ↔ ∀ e ∈ s.tags, e.2 < s.next := by
  simp only [coordinates, List.mem_toFinset, List.mem_map]
  exact ⟨fun h e he => h e.2 ⟨e, he, rfl⟩, fun h k ⟨e, he, hk⟩ => hk ▸ h e he⟩

theorem RefreshReplay.initial_coordinates_lt (G : Graph) :
    ∀ k ∈ (initial G).coordinates, k < (initial G).next := by
  rw [coordinates_lt_iff]
  intro e he
  simpa [initial] using (zipIdx_bounds he).2

theorem RefreshReplay.step_coordinates_lt {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (s : RefreshReplay)
    (hs : ∀ k ∈ s.coordinates, k < s.next) :
    ∀ k ∈ (step G op s).coordinates, k < (step G op s).next := by
  rw [coordinates_lt_iff] at hs ⊢
  intro e he
  simp only [step, List.mem_append, List.mem_filter] at he ⊢
  rcases he with ⟨he, _⟩ | he
  · have := hs e he
    omega
  · exact (zipIdx_bounds he).2

theorem RefreshReplay.degreeBlock_subset {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (s : RefreshReplay) :
    degreeBlock G op s ⊆ s.coordinates := by
  intro k hk
  simp only [degreeBlock, coordinates, List.mem_toFinset, List.mem_map, List.mem_filter] at hk ⊢
  obtain ⟨e, ⟨he, _⟩, rfl⟩ := hk
  exact ⟨e, he, rfl⟩

private theorem retained_of_step {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (s : RefreshReplay) {k : ℕ}
    (hk : k < s.next) (hm : k ∈ (step G op s).coordinates) :
    ∃ e ∈ s.tags, onVertex (vertex G op) e.1 = false ∧ e.2 = k := by
  simp only [coordinates, step, List.mem_toFinset, List.mem_map, List.mem_append,
    List.mem_filter] at hm
  obtain ⟨e, h, rfl⟩ := hm
  rcases h with ⟨he, hu⟩ | he
  · exact ⟨e, he, by simpa using hu, rfl⟩
  · have := (zipIdx_bounds he).1
    omega

/-- A tape coordinate removed by a repair test cannot appear in any later test. -/
theorem RefreshReplay.past_coordinates_of_degreeBlocks {n : ℕ} (G : Graph)
    (ops : List (RefreshTranscriptOp n G.length)) (s : RefreshReplay) {k : ℕ}
    (hk : k < s.next) (block : Finset ℕ) (hb : block ∈ degreeBlocks G ops s)
    (hm : k ∈ block) : k ∈ s.coordinates := by
  induction ops generalizing s with
  | nil => simp [degreeBlocks] at hb
  | cons op ops ih =>
    rw [degreeBlocks] at hb
    split at hb
    · rcases List.mem_cons.mp hb with rfl | ht
      · exact degreeBlock_subset G op s hm
      · have hk' : k < (step G op s).next := by simp [step]; omega
        obtain ⟨e, he, _, rfl⟩ := retained_of_step G op s hk (ih _ hk' ht)
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
    · have hk' : k < (step G op s).next := by simp [step]; omega
      obtain ⟨e, he, _, rfl⟩ := retained_of_step G op s hk (ih _ hk' hb)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem RefreshReplay.step_tags_nodup {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (s : RefreshReplay)
    (hs : ∀ k ∈ s.coordinates, k < s.next) (huniq : (s.tags.map Prod.snd).Nodup) :
    ((step G op s).tags.map Prod.snd).Nodup := by
  simp only [step, List.map_append]
  refine List.nodup_append'.mpr ⟨?_, ?_, ?_⟩
  · exact huniq.sublist ((List.filter_sublist).map Prod.snd)
  · simp [List.nodup_range']
  · intro k hk hf
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    obtain ⟨f, hf, hfEq⟩ := List.mem_map.mp hf
    have he' := (coordinates_lt_iff s).mp hs e (List.mem_filter.mp he).1
    have hf' := (zipIdx_bounds hf).1
    omega

/-- Distinct degree-repair tests in a fixed transcript inspect disjoint tape coordinates. -/
theorem RefreshReplay.pairwise_degreeBlocks {n : ℕ} (G : Graph)
    (ops : List (RefreshTranscriptOp n G.length)) (s : RefreshReplay)
    (hs : ∀ k ∈ s.coordinates, k < s.next)
    (huniq : (s.tags.map Prod.snd).Nodup) :
    (degreeBlocks G ops s).Pairwise Disjoint := by
  induction ops generalizing s with
  | nil => simp [degreeBlocks]
  | cons op ops ih =>
    have hstep := step_coordinates_lt G op s hs
    have hu := step_tags_nodup G op s hs huniq
    rw [degreeBlocks]
    split
    · refine List.pairwise_cons.mpr ⟨?_, ih _ hstep hu⟩
      intro block hb
      rw [Finset.disjoint_left]
      intro k ha hk
      have hkp := hs k (degreeBlock_subset G op s ha)
      have hkp' : k < (step G op s).next := by simp [step]; omega
      obtain ⟨f, hf, hf', hfk⟩ := retained_of_step G op s hkp
        (past_coordinates_of_degreeBlocks G ops (step G op s) hkp' block hb hk)
      simp only [degreeBlock, List.mem_toFinset, List.mem_map, List.mem_filter] at ha
      obtain ⟨e, ⟨he, he'⟩, hek⟩ := ha
      have hEq := List.inj_on_of_nodup_map huniq he hf (hek.trans hfk.symm)
      simp [hEq, hf'] at he'
    · exact ih _ hstep hu

theorem RefreshReplay.initial_pairwise_degreeBlocks {n : ℕ} (G : Graph)
    (ops : List (RefreshTranscriptOp n G.length)) :
    (degreeBlocks G ops (initial G)).Pairwise Disjoint :=
  pairwise_degreeBlocks G ops (initial G) (initial_coordinates_lt G) (List.nodup_zipIdx_map_snd G)

end AdaptiveRefresh.Main


namespace AdaptiveRefresh.Main

/-- Deterministic edge samples at successive analytical tape indices. -/
noncomputable def sampledBatch (p : ℝ) (ω : ℕ → ℝ) (k : ℕ) (edges : Graph) : Graph := by
  classical
  exact ((edges.zipIdx k).filter (fun e => ω e.2 < p)).map
    (fun e => {e.1 with weight := p⁻¹})

private theorem sampledBatch_cons (p : ℝ) (ω : ℕ → ℝ) (k : ℕ) (e : Edge) (es : Graph) :
    sampledBatch p ω k (e :: es) =
      (if ω k < p then [{e with weight := p⁻¹}] else []) ++ sampledBatch p ω (k + 1) es := by
  classical
  by_cases h : ω k < p <;> simp [sampledBatch, List.zipIdx_cons, h]

/-- Observables needed when matching actual sampling steps to a fixed transcript. -/
structure RefreshBoundary {n : ℕ} (initial final : RefreshState n) (sampled : Graph) : Prop where
  stopped : final.stopped = false
  pending : final.pending = []
  live : final.live = initial.live
  sparsifier : final.H = initial.H ++ sampled
  refreshes : final.refreshes = initial.refreshes
  counterRepairs : final.counterRepairs = initial.counterRepairs
  deletions : final.deletions = initial.deletions

/-- The machine consumes consecutive tape entries until its pending list is empty.
There is no call to the repair or deletion rules during this interval. -/
theorem refreshRun_flushPending (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (exact : Bool) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (edges : Graph) (hpending : (refreshRun n G η t exact S ω i).pending = edges)
    (hstop : (refreshRun n G η t exact S ω i).stopped = false) :
    RefreshBoundary
      (refreshRun n G η t exact S ω i)
      (refreshRun n G η t exact S ω (i + edges.length))
      (sampledBatch (samplingRate η (initialMaxDegree n G) G.length) ω i edges) := by
  classical
  induction edges generalizing i with
  | nil =>
    simpa [sampledBatch] using (show RefreshBoundary
      (refreshRun n G η t exact S ω i) (refreshRun n G η t exact S ω i) [] from
      ⟨hstop, hpending, rfl, by simp, rfl, rfl, rfl⟩)
  | cons e es ih =>
    let s := refreshRun n G η t exact S ω i
    let u := refreshRun n G η t exact S ω (i + 1)
    let p := samplingRate η (initialMaxDegree n G) G.length
    let head : Graph := if ω i < p then [{e with weight := p⁻¹}] else []
    have hUpdate : u.pending = es ∧ u.stopped = false ∧ u.live = s.live ∧
        u.H = s.H ++ head ∧ u.refreshes = s.refreshes ∧
        u.counterRepairs = s.counterRepairs ∧ u.deletions = s.deletions := by
      have hEq : u = refreshStep n G η t exact S ω i s := rfl
      rw [hEq]
      change s.pending = e :: es at hpending
      change s.stopped = false at hstop
      simp only [refreshStep, hstop, Bool.false_eq_true, ↓reduceIte, hpending]
      by_cases h : ω i < p <;> simp [p, head, h, hstop]
    rcases hUpdate with ⟨hpend, hst, hlive, hH, hr, hc, hd⟩
    have tail := ih (i + 1) hpend hst
    rw [List.length_cons, show i + (es.length + 1) = (i + 1) + es.length by omega]
    rw [sampledBatch_cons]
    exact ⟨tail.stopped, tail.pending, tail.live.trans hlive,
      by rw [tail.sparsifier, hH, List.append_assoc], tail.refreshes.trans hr,
      tail.counterRepairs.trans hc, tail.deletions.trans hd⟩

end AdaptiveRefresh.Main


namespace AdaptiveRefresh.Main

open RefreshReplay

/-- Reconstruct the sparsifier from the last sample coordinate of each live edge. -/
noncomputable def RefreshReplay.sparsifier (p : ℝ) (ω : ℕ → ℝ) (s : RefreshReplay) : Graph := by
  classical
  exact (s.tags.filter (fun e => ω e.2 < p)).map (fun e => {e.1 with weight := p⁻¹})

theorem RefreshReplay.initial_sparsifier (p : ℝ) (ω : ℕ → ℝ) (G : Graph) :
    sparsifier p ω (initial G) = sampledBatch p ω 0 G := rfl

theorem RefreshReplay.step_sparsifier {n : ℕ} (p : ℝ) (ω : ℕ → ℝ)
    (G : Graph) (op : RefreshTranscriptOp n G.length) (s : RefreshReplay) :
    sparsifier p ω (step G op s) =
      removeIncident (sparsifier p ω s) (vertex G op) ++
        sampledBatch p ω (s.next + 1) (incident (afterDeletion G op s) (vertex G op)) := by
  classical
  simp only [sparsifier, step, List.filter_append, List.map_append, sampledBatch]
  congr 1
  unfold removeIncident
  rw [List.filter_map]
  simp only [List.filter_filter]
  congr 2
  funext e
  rcases e with ⟨e, k⟩
  simp only [Function.comp_apply, onVertex]
  by_cases hx : ω k < p <;> by_cases hu : e.u = vertex G op <;>
    by_cases hv : e.v = vertex G op <;> simp [hx, hu, hv]

/-- The retained edges agree with the live graph when edge tags are read without indices. -/
theorem RefreshReplay.step_tags_perm {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (s : RefreshReplay)
    (hlive : (s.tags.map Prod.fst).Perm s.live)
    (hdel : removeIncident s.live (vertex G op) =
      removeIncident (afterDeletion G op s) (vertex G op)) :
    ((step G op s).tags.map Prod.fst).Perm (step G op s).live := by
  let u := vertex G op
  let live := afterDeletion G op s
  have hfilter :
      (s.tags.filter (fun e => !onVertex u e.1)).map Prod.fst =
        removeIncident (s.tags.map Prod.fst) u := by
    unfold removeIncident
    rw [List.filter_map]
    congr 2
    funext e
    simp only [Function.comp_apply, onVertex]
    by_cases hu : e.1.u = u <;> by_cases hv : e.1.v = u <;> simp [hu, hv]
  have hpartition : (removeIncident live u ++ incident live u).Perm live := by
    have h₁ : removeIncident live u = live.filter (fun e => !onVertex u e) := by
      unfold removeIncident
      congr 1
      funext e
      by_cases hu : e.u = u <;> by_cases hv : e.v = u <;> simp [hu, hv, onVertex]
    have h₂ : incident live u = live.filter (onVertex u) := rfl
    rw [h₁, h₂]
    simpa only [Bool.not_not] using List.filter_append_perm (fun e => !onVertex u e) live
  change ((s.tags.filter (fun e => !onVertex u e.1) ++
      (incident live u).zipIdx (s.next + 1)).map Prod.fst).Perm live
  simp only [List.map_append]
  rw [hfilter, List.zipIdx_map_fst]
  have hh := (hlive.filter (fun e : Edge => decide (e.u ≠ u ∧ e.v ≠ u)))
  change (removeIncident (s.tags.map Prod.fst) u).Perm (removeIncident s.live u) at hh
  rw [hdel] at hh
  exact (hh.append_right _).trans hpartition

/-- In a valid replay the degree test uses exactly one coordinate per live incident edge. -/
theorem RefreshReplay.degreeBlock_card {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (s : RefreshReplay)
    (hlive : (s.tags.map Prod.fst).Perm s.live)
    (huniq : (s.tags.map Prod.snd).Nodup) :
    (degreeBlock G op s).card = (incident s.live (vertex G op)).length := by
  let pred := onVertex (vertex G op)
  have hfilter := hlive.filter pred
  rw [List.filter_map] at hfilter
  change ((s.tags.filter (fun e => pred e.1)).map Prod.fst).Perm (incident s.live (vertex G op)) at hfilter
  have hcard := hfilter.length_eq
  rw [List.length_map] at hcard
  have hsub := (List.filter_sublist (p := fun e : Edge × ℕ => pred e.1) (l := s.tags)).map Prod.snd
  unfold degreeBlock
  rw [List.toFinset_card_of_nodup (huniq.sublist hsub), List.length_map]
  exact hcard

end AdaptiveRefresh.Main



namespace AdaptiveRefresh.Main

open RefreshReplay

def refreshOpDeletes {n m : ℕ} : RefreshTranscriptOp n m → ℕ
  | .inl _ => 1
  | .inr _ => 0

def refreshOpCounters {n m : ℕ} : RefreshTranscriptOp n m → ℕ
  | .inl _ => 0
  | .inr (_, b) => if b then 1 else 0

structure RecordedRefresh {n : ℕ} (G : Graph) (η : ℝ) (s u : RefreshState n)
    (op : RefreshTranscriptOp n G.length) : Prop where
  live : u.live = afterDeletion G op ⟨s.live, [], 0⟩
  sparsifier : u.H = removeIncident s.H (vertex G op)
  pending : u.pending = incident u.live (vertex G op)
  stopped : u.stopped = false
  refreshes : u.refreshes = s.refreshes + 1
  deletions : u.deletions = s.deletions + refreshOpDeletes op
  counterRepairs : u.counterRepairs = s.counterRepairs + refreshOpCounters op
  degreeTest : ∀ v : Fin n, isDegree op = true → v.val = vertex G op →
    η * initialMaxDegree n G / 2 < |degree n s.H v - degree n s.live v|

private theorem degreeChoice_degreeTest {n : ℕ} (η Δ : ℝ) (s : RefreshState n)
    (v : Fin n) (h : degreeChoice η Δ s = some v) :
    η * Δ / 2 < |degree n s.H v - degree n s.live v| := by
  classical
  unfold degreeChoice at h
  have hm := List.mem_of_head? h
  exact of_decide_eq_true (List.mem_filter.mp hm).2

/-- When a pending batch has finished, the next step either stops or records exactly
one contraction. The recorded deletion index refers to the initial edge list. -/
theorem refreshStep_recorded {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n)
    (hstop : s.stopped = false) (hpend : s.pending = [])
    (hsub : s.live.Sublist G) :
    let u := refreshStep n G η t false S ω i s
    (u = {s with stopped := true}) ∨
      ∃ op, RecordedRefresh G η s u op ∧ (refreshOpDeletes op = 1 → s.deletions < t) := by
  classical
  dsimp only
  simp only [refreshStep, hstop, Bool.false_eq_true, ↓reduceIte, hpend]
  cases hc : counterChoice (initialMaxDegree n G) false s with
  | some v =>
    refine Or.inr ⟨.inr (v, true), ?_, by simp [refreshOpDeletes]⟩
    constructor <;> simp [vertex, afterDeletion, isDegree,
      contract, hstop, refreshOpDeletes, refreshOpCounters]
  | none =>
    cases hv : degreeChoice η (initialMaxDegree n G) s with
    | some v =>
      refine Or.inr ⟨.inr (v, false), ?_, by simp [refreshOpDeletes]⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp [vertex, afterDeletion, isDegree, contract, hstop,
        refreshOpDeletes, refreshOpCounters]
      intro w hw
      have he : w = v := Fin.ext hw
      subst w
      exact degreeChoice_degreeTest η (initialMaxDegree n G) s v hv
    | none =>
      by_cases hd : t ≤ s.deletions
      · simp [hd, hpend]
      · simp only [hd, ↓reduceIte]
        generalize hresp : S (s.history.1 ++ [s.H.length] ++
          s.H.flatMap (fun e => [e.id, e.u, e.v]), s.history.2.1 ++ s.H.map Edge.weight,
          s.history.2.2) = response
        rcases response with ⟨cmd, reals⟩
        rcases cmd with _ | ⟨tag, cmd⟩
        · exact Or.inl (by simp only [hpend])
        rcases tag with _ | tag
        · exact Or.inl (by simp only [hpend])
        rcases tag with _ | tag
        swap
        · exact Or.inl (by simp only [hpend])
        rcases cmd with _ | ⟨id, cmd⟩
        · exact Or.inl (by simp only [hpend])
        rcases cmd with _ | ⟨_, _⟩
        swap
        · exact Or.inl (by simp only [hpend])
        rcases reals with _ | ⟨_, _⟩
        swap
        · exact Or.inl (by simp only [hpend])
        simp only [Nat.zero_add]
        cases hfind : s.live.find? (fun e => e.id = id) with
        | none => simp [hfind, hpend]
        | some e =>
          by_cases hu : e.u < n
          · simp only [hfind, hu, ↓reduceDIte]
            have hm : e ∈ G := hsub.subset (List.mem_of_find?_eq_some hfind)
            have heid : e.id = id := by simpa using List.find?_some hfind
            obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hm
            refine Or.inr ⟨.inl ⟨k, hk⟩, ?_, fun _ => Nat.lt_of_not_ge hd⟩
            constructor <;> simp [vertex, afterDeletion, he, heid, isDegree, contract,
              hstop, refreshOpDeletes, refreshOpCounters]
          · simp [hfind, hu, hpend]

end AdaptiveRefresh.Main





namespace AdaptiveRefresh.Main

open RefreshReplay

/-- Agreement between an analytical run at a batch boundary and a fixed transcript. -/
structure ReplayAgrees {n : ℕ} (p : ℝ) (ω : ℕ → ℝ) (q : RefreshReplay)
    (s : RefreshState n) : Prop where
  stopped : s.stopped = false
  pending : s.pending = []
  live : s.live = q.live
  sparsifier : s.H = RefreshReplay.sparsifier p ω q

theorem replayAgrees_initial (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) :
    ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω (initial G)
      (refreshRun n G η t false S ω (initial G).next) := by
  have h := refreshRun_flushPending n G η t false S ω 0 G rfl rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [initial] using h.stopped
  · simpa [initial] using h.pending
  · simpa [initial, refreshRun] using h.live
  · rw [initial_sparsifier]
    simpa [initial, refreshRun] using h.sparsifier

/-- A recorded contraction and its pending samples preserve replay agreement.
The count fields advance by the recorded operation. -/
theorem replayAgrees_step (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (q : RefreshReplay)
    (op : RefreshTranscriptOp n G.length)
    (h : ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω q
      (refreshRun n G η t false S ω q.next))
    (ho : RecordedRefresh G η (refreshRun n G η t false S ω q.next)
      (refreshRun n G η t false S ω (q.next + 1)) op) :
    let s := refreshRun n G η t false S ω q.next
    let u := refreshRun n G η t false S ω (step G op q).next
    ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω (step G op q) u ∧
      u.refreshes = s.refreshes + 1 ∧
      u.deletions = s.deletions + refreshOpDeletes op ∧
      u.counterRepairs = s.counterRepairs + refreshOpCounters op := by
  let p := samplingRate η (initialMaxDegree n G) G.length
  let s := refreshRun n G η t false S ω q.next
  let v := refreshRun n G η t false S ω (q.next + 1)
  let batch := incident (afterDeletion G op q) (vertex G op)
  have hvLive : v.live = afterDeletion G op q := by
    change v.live = _
    rw [ho.live, h.live]
    cases op <;> rfl
  have hvpend : v.pending = batch := ho.pending.trans (congrArg (fun g => incident g (vertex G op)) hvLive)
  have flush := refreshRun_flushPending n G η t false S ω (q.next + 1) batch hvpend ho.stopped
  refine ⟨⟨flush.stopped, flush.pending, flush.live.trans hvLive, ?_⟩,
    flush.refreshes.trans ho.refreshes, flush.deletions.trans ho.deletions,
    flush.counterRepairs.trans ho.counterRepairs⟩
  change (refreshRun n G η t false S ω (q.next + 1 + batch.length)).H =
    RefreshReplay.sparsifier p ω (step G op q)
  rw [flush.sparsifier, ho.sparsifier, h.sparsifier, step_sparsifier]

theorem RefreshReplay.step_live_sublist {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (q : RefreshReplay) (h : q.live.Sublist G) :
    (step G op q).live.Sublist G := by
  cases op with
  | inl k => exact List.filter_sublist.trans h
  | inr op => exact h

/-- A deletion is incident to its mandatory refresh vertex. With unique edge ids,
deleting it before refreshing does not affect the nonincident part of the graph. -/
theorem RefreshReplay.afterDeletion_removeIncident {n : ℕ}
    (G : Graph) (op : RefreshTranscriptOp n G.length) (q : RefreshReplay)
    (hG : ValidGraph n G) (hsub : q.live.Sublist G) :
    removeIncident q.live (vertex G op) =
      removeIncident (afterDeletion G op q) (vertex G op) := by
  cases op with
  | inr pair => rfl
  | inl i =>
    simp only [afterDeletion, vertex, removeIncident, List.filter_filter]
    apply List.filter_congr
    intro e he
    by_cases hid : e.id = G[i].id
    · have hEq : e = G[i] :=
        List.inj_on_of_nodup_map hG.1 (hsub.subset he) (List.getElem_mem i.isLt) hid
      simp [hEq]
    · simp [show e.id ≠ G[i.val].id from hid]

/-- At every replay boundary the edge tags exhaust exactly the current live edges. -/
theorem RefreshReplay.step_tags_perm_of_valid {n : ℕ}
    (G : Graph) (op : RefreshTranscriptOp n G.length) (q : RefreshReplay)
    (hG : ValidGraph n G) (hsub : q.live.Sublist G) (hperm : (q.tags.map Prod.fst).Perm q.live) :
    ((step G op q).tags.map Prod.fst).Perm (step G op q).live :=
  step_tags_perm G op q hperm (afterDeletion_removeIncident G op q hG hsub)

end AdaptiveRefresh.Main





namespace AdaptiveRefresh.Main
open RefreshReplay

private theorem refreshStep_bounds {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n)
    (hsub : s.live.Sublist G) (hdel : s.deletions ≤ t) :
    let u := refreshStep n G η t false S ω i s
    u.live.Sublist G ∧ u.deletions ≤ t ∧ s.refreshes ≤ u.refreshes := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | nil =>
      rcases refreshStep_recorded G η t S ω i s hst hpend hsub with h | ⟨op, ho, hallowed⟩
      · simp [h, hsub, hdel]
      · refine ⟨?_, ?_, by rw [ho.refreshes]; omega⟩
        · rw [ho.live]
          cases op with
          | inl k => exact List.filter_sublist.trans hsub
          | inr _ => exact hsub
        · rw [ho.deletions]
          cases op with
          | inl k => have h := hallowed rfl; simp only [refreshOpDeletes]; omega
          | inr _ => simpa [refreshOpDeletes] using hdel
    | cons _ _ => simp [refreshStep, hst, hpend, hsub, hdel]
  · simp [refreshStep, hst, hsub, hdel]

theorem refreshRun_live_deletion_bounds (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := refreshRun n G η t false S ω i
    s.live.Sublist G ∧ s.deletions ≤ t := by
  induction i with
  | zero => simp [refreshRun]
  | succ i ih =>
    exact ⟨(refreshStep_bounds G η t S ω i _ ih.1 ih.2).1,
      (refreshStep_bounds G η t S ω i _ ih.1 ih.2).2.1⟩

theorem refreshRun_refreshes_monotone (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) :
    Monotone (fun i => (refreshRun n G η t false S ω i).refreshes) := by
  apply monotone_nat_of_le_succ
  intro i
  have h := refreshRun_live_deletion_bounds n G η t S ω i
  exact (refreshStep_bounds G η t S ω i _ h.1 h.2).2.2

private theorem refreshRun_eq_of_stopped (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i j : ℕ) (hij : i ≤ j)
    (h : (refreshRun n G η t false S ω i).stopped = true) :
    refreshRun n G η t false S ω j = refreshRun n G η t false S ω i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, refreshRun, ih]
    simp [refreshStep, h]

/-- A real execution follows each recorded operation of the fixed transcript. -/
inductive RealizedRefreshes (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) :
    RefreshReplay → List (RefreshTranscriptOp n G.length) → RefreshReplay → Prop where
  | nil (q : RefreshReplay) : RealizedRefreshes n G η t S ω q [] q
  | cons {q last : RefreshReplay} {op : RefreshTranscriptOp n G.length} {ops}
      (recorded : RecordedRefresh G η (refreshRun n G η t false S ω q.next)
        (refreshRun n G η t false S ω (q.next + 1)) op)
      (tail : RealizedRefreshes n G η t S ω (step G op q) ops last) :
      RealizedRefreshes n G η t S ω q (op :: ops) last

theorem exists_realizedRefreshes (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (j r : ℕ) (q : RefreshReplay)
    (ha : ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω q
      (refreshRun n G η t false S ω q.next))
    (hr : (refreshRun n G η t false S ω q.next).refreshes + r ≤
      (refreshRun n G η t false S ω j).refreshes) :
    ∃ ops last, ops.length = r ∧ RealizedRefreshes n G η t S ω q ops last := by
  induction r generalizing q with
  | zero => exact ⟨[], q, rfl, .nil q⟩
  | succ r ih =>
    let s := refreshRun n G η t false S ω q.next
    have hj : q.next + 1 ≤ j := by
      by_contra h
      have hle : j ≤ q.next := by omega
      have hMono : (refreshRun n G η t false S ω j).refreshes ≤
          (refreshRun n G η t false S ω q.next).refreshes :=
        refreshRun_refreshes_monotone n G η t S ω hle
      omega
    have hsub := (refreshRun_live_deletion_bounds n G η t S ω q.next).1
    have hrec := refreshStep_recorded G η t S ω q.next s ha.stopped ha.pending hsub
    change (refreshRun n G η t false S ω (q.next + 1) = {s with stopped := true}) ∨
      ∃ op, RecordedRefresh G η s (refreshRun n G η t false S ω (q.next + 1)) op ∧
        (refreshOpDeletes op = 1 → s.deletions < t) at hrec
    rcases hrec with hstop | ⟨op, hRec, _⟩
    · have hst : (refreshRun n G η t false S ω (q.next + 1)).stopped = true := by rw [hstop]
      have he := refreshRun_eq_of_stopped n G η t S ω _ _ hj hst
      rw [hstop] at he
      have hk := congrArg RefreshState.refreshes he
      change (refreshRun n G η t false S ω j).refreshes = s.refreshes at hk
      change s.refreshes + (r + 1) ≤ _ at hr
      omega
    · obtain ⟨hAgree, hNext, _, _⟩ := replayAgrees_step n G η t S ω q op ha hRec
      have hk : (refreshRun n G η t false S ω (step G op q).next).refreshes + r ≤
          (refreshRun n G η t false S ω j).refreshes := by rw [hNext]; omega
      obtain ⟨ops, last, hlen, ht⟩ := ih (step G op q) hAgree hk
      exact ⟨op :: ops, last, by simp [hlen], .cons hRec ht⟩

/-- Replaying all realized operations accounts for every refresh, classified by kind. -/
theorem RealizedRefreshes.counts {n : ℕ} {G : Graph} {η : ℝ} {t : ℕ}
    {S : Strategy} {ω : ℕ → ℝ} {q last : RefreshReplay} {ops : List (RefreshTranscriptOp n G.length)}
    (h : RealizedRefreshes n G η t S ω q ops last)
    (ha : ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω q
      (refreshRun n G η t false S ω q.next)) :
    let a := refreshRun n G η t false S ω q.next
    let b := refreshRun n G η t false S ω last.next
    b.refreshes = a.refreshes + ops.length ∧
    b.deletions + b.counterRepairs + (degreeBlocks G ops q).length =
      a.deletions + a.counterRepairs + ops.length := by
  induction h with
  | nil q => simp [degreeBlocks]
  | @cons q last op ops hRec tail ih =>
    obtain ⟨ha', hr, hd, hc⟩ := replayAgrees_step n G η t S ω q op ha hRec
    have hh := ih ha'
    dsimp only at hh ⊢
    rcases hh with ⟨hR, hKinds⟩
    constructor
    · simp only [List.length_cons]
      omega
    · rw [hd, hc] at hKinds
      simp only [List.length_cons, degreeBlocks]
      cases op with
      | inl k => simp [isDegree, refreshOpDeletes, refreshOpCounters] at hKinds ⊢; omega
      | inr pair =>
        rcases pair with ⟨v, b⟩
        cases b <;> simp [isDegree, refreshOpDeletes, refreshOpCounters] at hKinds ⊢ <;> omega

end AdaptiveRefresh.Main




namespace AdaptiveRefresh.Main

theorem pairWeights_sum_eq_incident_weight (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).map Edge.weight).sum := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then e.weight else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv⟩
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then e.weight else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then e.weight else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]

theorem degree_eq_incident_weight (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) (u : Fin n) :
    degree n L u = ((incident L u.val).map Edge.weight).sum := by
  exact pairWeights_sum_eq_incident_weight n L hL u

end AdaptiveRefresh.Main


namespace AdaptiveRefresh.Main

/-- A centered Bernoulli moment bound with a variance factor proportional to its rate. -/
theorem centeredBernoulli_expMoment_le (p s : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hs : |s| ≤ 1) :
    p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (0 - p)) ≤
      Real.exp (p * s ^ 2) := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have exp_bound (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
    have h := (le_abs_self (Real.exp x - 1 - x)).trans (Real.abs_exp_sub_one_sub_id_le hx)
    linarith
  have ha : |s * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_right hs hq).trans (by linarith)
  have hb : |s * (0 - p)| ≤ 1 := by
    rw [zero_sub, abs_mul, abs_neg, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_right hs hp).trans (by simpa using hp1)
  calc
    _ ≤ p * (1 + s * (1 - p) + (s * (1 - p)) ^ 2) +
        (1 - p) * (1 + s * (0 - p) + (s * (0 - p)) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (exp_bound _ ha) hp)
        (mul_le_mul_of_nonneg_left (exp_bound _ hb) hq)
    _ = 1 + p * (1 - p) * s ^ 2 := by ring
    _ ≤ 1 + p * s ^ 2 := by
      have h : p * p * s ^ 2 ≥ 0 := by positivity
      nlinarith
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (p * s ^ 2)

/-- The concentration exponent obtained by using the Chernoff parameter η/4. -/
theorem degreeTest_exponent (p η Δ d : ℝ)
    (hp : 0 ≤ p) (hd : d ≤ Δ) :
    -(η / 4) * (η * p * Δ / 2) + d * (p * (η / 4) ^ 2) ≤ -(η ^ 2 * p * Δ) / 16 := by
  have h := mul_le_mul_of_nonneg_right hd (show 0 ≤ p * (η / 4) ^ 2 by positivity)
  nlinarith

/-- The stipulated sampling rate makes the two-sided Chernoff estimate at most m⁻¹⁶. -/
theorem degreeTest_exp_le_inv_pow (m : ℕ) (hm : 2 ≤ m) :
    2 * Real.exp (-625 * Real.log (m : ℝ) ^ 2) ≤ ((m : ℝ)⁻¹) ^ 16 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) hm2)
  have hExp : -625 * Real.log (m : ℝ) ^ 2 ≤ -(17 * Real.log (m : ℝ)) := by
    have h := mul_nonneg (show 0 ≤ Real.log (m : ℝ) - 1/2 by linarith)
      (show 0 ≤ Real.log (m : ℝ) by linarith)
    nlinarith
  calc
    _ ≤ (m : ℝ) * Real.exp (-(17 * Real.log (m : ℝ))) :=
      mul_le_mul hm2 (Real.exp_le_exp.mpr hExp) (by positivity) (by positivity)
    _ = _ := by
      have h17 : Real.exp (17 * Real.log (m : ℝ)) = (m : ℝ) ^ 17 := by
        simpa [Real.exp_log hm0] using Real.exp_nat_mul (Real.log (m : ℝ)) 17
      rw [Real.exp_neg, h17]
      rw [show (17 : ℕ) = 16 + 1 from rfl, pow_succ, inv_pow]
      field_simp [hm0.ne'] <;> ring

end AdaptiveRefresh.Main







open MeasureTheory ProbabilityTheory

namespace AdaptiveRefresh.Main

local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

private theorem tapeThreshold_prob (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) :
    continuousTapeLaw.real {ω | ω i < p} = p := by
  have hMap : continuousTapeLaw.map (fun ω : ℕ → ℝ => ω i) =
      (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by
    unfold continuousTapeLaw
    exact Measure.infinitePi_map_eval _ i
  have hpre : {ω : ℕ → ℝ | ω i < p} = (fun ω : ℕ → ℝ => ω i) ⁻¹' Set.Iio p := rfl
  change (continuousTapeLaw {ω : ℕ → ℝ | ω i < p}).toReal = p
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Iio, hMap,
    Measure.restrict_apply measurableSet_Iio]
  have hInter : Set.Iio p ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨hx, hl, _⟩
      exact ⟨hl, hx⟩
    · rintro ⟨hl, hx⟩
      exact ⟨hx, hl, hx.trans_le hp1⟩
  rw [hInter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hp]

noncomputable def centeredTapeBit (p : ℝ) (i : ℕ) (ω : ℕ → ℝ) : ℝ :=
  if ω i < p then 1 - p else 0 - p

private theorem centeredTapeBit_measurable (p : ℝ) (i : ℕ) :
    Measurable (centeredTapeBit p i) :=
  Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

private theorem centeredTapeBit_indep (p : ℝ) :
    iIndepFun (centeredTapeBit p) continuousTapeLaw := by
  unfold continuousTapeLaw
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => if x < p then 1 - p else 0 - p)
    (fun _ => Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem centeredTapeBit_exp_split (p s : ℝ) (i : ℕ) :
    (fun ω => Real.exp (s * centeredTapeBit p i ω)) =
      (fun _ => Real.exp (s * (0 - p))) +
        Set.indicator {ω : ℕ → ℝ | ω i < p}
          (fun _ => Real.exp (s * (1 - p)) - Real.exp (s * (0 - p))) := by
  funext ω
  by_cases h : ω i < p <;> simp [centeredTapeBit, h]

private theorem centeredTapeBit_exp_integrable (p s : ℝ) (i : ℕ) :
    Integrable (fun ω => Real.exp (s * centeredTapeBit p i ω)) continuousTapeLaw := by
  rw [centeredTapeBit_exp_split]
  have hA : MeasurableSet {ω : ℕ → ℝ | ω i < p} :=
    measurableSet_lt (measurable_pi_apply i) measurable_const
  exact (integrable_const _).add ((integrable_const _).indicator hA)

private theorem centeredTapeBit_mgf (p s : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) :
    mgf (centeredTapeBit p i) continuousTapeLaw s =
      p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (0 - p)) := by
  have hA : MeasurableSet {ω : ℕ → ℝ | ω i < p} :=
    measurableSet_lt (measurable_pi_apply i) measurable_const
  rw [mgf, centeredTapeBit_exp_split]
  let c := Real.exp (s * (0 - p))
  let d := Real.exp (s * (1 - p)) - c
  change (∫ ω, c + ({u : ℕ → ℝ | u i < p}.indicator (fun _ => d)) ω ∂continuousTapeLaw) = _
  rw [integral_add (integrable_const c) ((integrable_const d).indicator hA),
    integral_const, integral_indicator_const _ hA, tapeThreshold_prob p hp hp1]
  dsimp only [c, d]
  simp only [probReal_univ, smul_eq_mul]
  ring

/-- Under the continuous tape law, any fixed block of incident-edge samples obeys the
two-sided degree-test bound at the sampling rate of Lemma 4.2. -/
theorem continuousTapeLaw_degreeTest (indices : Finset ℕ) (p η Δ : ℝ) (m : ℕ)
    (hm : 2 ≤ m) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hdegree : (indices.card : ℝ) ≤ Δ)
    (hrate : η ^ 2 * p * Δ = 10000 * Real.log (m : ℝ) ^ 2) :
    continuousTapeLaw {ω | η * p * Δ / 2 <
      |∑ i ∈ indices, centeredTapeBit p i ω|} ≤ ENNReal.ofReal ((m : ℝ)⁻¹ ^ 16) := by
  classical
  let X : (ℕ → ℝ) → ℝ := ∑ i ∈ indices, centeredTapeBit p i
  let a := η * p * Δ / 2
  let s := η / 4
  let bound := Real.exp (-625 * Real.log (m : ℝ) ^ 2)
  have hInd := centeredTapeBit_indep p
  have hX := centeredTapeBit_measurable p
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsAbs : |s| ≤ 1 := by rw [abs_of_nonneg hs]; dsimp [s]; linarith
  have hInt (v : ℝ) : Integrable (fun ω => Real.exp (v * X ω)) continuousTapeLaw :=
    hInd.integrable_exp_mul_sum hX (fun i _ => centeredTapeBit_exp_integrable p v i)
  have hMgf (v : ℝ) (hv : |v| ≤ 1) :
      mgf X continuousTapeLaw v ≤ Real.exp ((indices.card : ℝ) * (p * v ^ 2)) := by
    change mgf (∑ i ∈ indices, centeredTapeBit p i) continuousTapeLaw v ≤ _
    rw [hInd.mgf_sum hX indices]
    calc
      _ ≤ ∏ _i ∈ indices, Real.exp (p * v ^ 2) := by
        refine Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => ?_)
        rw [centeredTapeBit_mgf p v hp hp1]
        exact centeredBernoulli_expMoment_le p v hp hp1 hv
      _ = _ := by rw [Finset.prod_const, Real.exp_nat_mul]
  have hExponent : -s * a + (indices.card : ℝ) * (p * s ^ 2) ≤
      -625 * Real.log (m : ℝ) ^ 2 := by
    dsimp [s, a]
    apply (degreeTest_exponent p η Δ (indices.card : ℝ) hp hdegree).trans
    rw [hrate]
    ring_nf
    exact le_rfl
  have hUpper : continuousTapeLaw.real {ω | a ≤ X ω} ≤ bound := by
    refine (measure_ge_le_exp_mul_mgf a hs (hInt s)).trans ?_
    calc
      _ ≤ Real.exp (-s * a) * Real.exp ((indices.card : ℝ) * (p * s ^ 2)) :=
        mul_le_mul_of_nonneg_left (hMgf s hsAbs) (by positivity)
      _ = Real.exp (-s * a + (indices.card : ℝ) * (p * s ^ 2)) := by rw [Real.exp_add]
      _ ≤ bound := Real.exp_le_exp.mpr hExponent
  have hLower : continuousTapeLaw.real {ω | X ω ≤ -a} ≤ bound := by
    refine (measure_le_le_exp_mul_mgf (-a) (neg_nonpos.mpr hs) (hInt (-s))).trans ?_
    have hNeg := hMgf (-s) (by simpa only [abs_neg] using hsAbs)
    simp only [neg_neg, neg_sq] at hNeg ⊢
    refine (mul_le_mul_of_nonneg_left hNeg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hExponent])
  have hSub : {ω | a < |X ω|} ⊆ {ω | a ≤ X ω} ∪ {ω | X ω ≤ -a} := by
    intro ω hω
    change a < |X ω| at hω
    rcases lt_abs.mp hω with h | h
    · exact Or.inl h.le
    · exact Or.inr (by simpa only [Set.mem_ofPred_eq, neg_neg] using neg_le_neg h.le)
  have hBad : continuousTapeLaw.real {ω | a < |X ω|} ≤ 2 * bound :=
    (measureReal_mono hSub).trans <| (measureReal_union_le _ _).trans (by linarith)
  have hBad' : continuousTapeLaw.real {ω | a < |X ω|} ≤ (m : ℝ)⁻¹ ^ 16 :=
    hBad.trans (degreeTest_exp_le_inv_pow m hm)
  simp only [X, Finset.sum_apply] at hBad'
  simpa [a, Measure.real] using ENNReal.ofReal_le_ofReal hBad'

end AdaptiveRefresh.Main





open scoped BigOperators

namespace AdaptiveRefresh.Main
open RefreshReplay

private theorem sampledWeight_as_tag_sum (p : ℝ) (ω : ℕ → ℝ) (v : ℕ)
    (tags : List (Edge × ℕ)) :
    ((incident ((tags.filter (fun e => ω e.2 < p)).map
      (fun e => {e.1 with weight := p⁻¹})) v).map Edge.weight).sum =
      ((tags.filter (fun e => onVertex v e.1)).map
        (fun e => if ω e.2 < p then p⁻¹ else 0)).sum := by
  classical
  induction tags with
  | nil => rfl
  | cons e es ih =>
    simp [incident, onVertex] at ih
    rcases e with ⟨e, i⟩
    by_cases h : ω i < p <;> by_cases hu : e.u = v <;> by_cases hv : e.v = v <;>
      simp [incident, onVertex, h, hu, hv, ih]

private theorem list_ones {G : Graph} (h : ∀ e ∈ G, e.weight = 1) :
    (G.map Edge.weight).sum = (G.length : ℝ) := by
  induction G with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [h e (by simp), ih (fun f hf => h f (by simp [hf])), add_comm]

/-- A violated degree test at a replay boundary is exactly the corresponding
centered Bernoulli test on the sampled incident coordinates. -/
theorem RefreshReplay.degreeTest_matches {n : ℕ} (G : Graph)
    (op : RefreshTranscriptOp n G.length) (q : RefreshReplay) (v : Fin n)
    (hv : v.val = vertex G op) (p : ℝ) (ω : ℕ → ℝ) (hp : 0 < p)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1)
    (hLive : q.live.Sublist G) (hPerm : (q.tags.map Prod.fst).Perm q.live)
    (huniq : (q.tags.map Prod.snd).Nodup) :
    p * (degree n (sparsifier p ω q) v - degree n q.live v) =
      ∑ i ∈ degreeBlock G op q, centeredTapeBit p i ω := by
  classical
  let A := degreeBlock G op q
  let tags := q.tags.filter (fun e => onVertex (vertex G op) e.1)
  have hende (e : Edge) (he : e ∈ G) : e.u < n ∧ e.v < n ∧ e.u ≠ e.v := by
    obtain ⟨hu, hv, hne, _⟩ := hG.2 e he
    exact ⟨hu, hv, hne⟩
  have hLiveDegree : degree n q.live v = (A.card : ℝ) := by
    rw [degree_eq_incident_weight n _ (fun e he => hende e (hLive.subset he)), list_ones]
    · rw [degreeBlock_card G op q hPerm huniq, hv]
    · intro e he
      exact hw e (hLive.subset (List.mem_filter.mp he).1)
  have hHvalid (e : Edge) (he : e ∈ sparsifier p ω q) :
      e.u < n ∧ e.v < n ∧ e.u ≠ e.v := by
    rw [sparsifier] at he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    apply hende f.1
    exact hLive.subset (hPerm.mem_iff.mp (List.mem_map.mpr ⟨f, (List.mem_filter.mp hf).1, rfl⟩))
  have hHdegree : degree n (sparsifier p ω q) v =
      ∑ i ∈ A, if ω i < p then p⁻¹ else 0 := by
    rw [degree_eq_incident_weight n _ hHvalid, hv]
    change ((incident ((q.tags.filter (fun e => ω e.2 < p)).map
      (fun e => {e.1 with weight := p⁻¹})) (vertex G op)).map Edge.weight).sum = _
    rw [sampledWeight_as_tag_sum]
    change (tags.map (fun e => if ω e.2 < p then p⁻¹ else 0)).sum = _
    have hN : (tags.map Prod.snd).Nodup :=
      huniq.sublist (List.filter_sublist.map _)
    change _ = ∑ i ∈ (tags.map Prod.snd).toFinset, if ω i < p then p⁻¹ else 0
    rw [List.sum_toFinset _ hN, List.map_map]
    rfl
  change p * (degree n (sparsifier p ω q) v - degree n q.live v) =
      ∑ i ∈ A, centeredTapeBit p i ω
  rw [hLiveDegree, hHdegree, mul_sub, Finset.mul_sum]
  have hsum : (∑ _i ∈ A, p) = p * (A.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ω i < p <;> simp [centeredTapeBit, h, mul_inv_cancel₀ hp.ne']

end AdaptiveRefresh.Main




open scoped BigOperators

namespace AdaptiveRefresh.Main

private theorem incident_weight_of_unweighted (G : Graph) (hw : ∀ e ∈ G, e.weight = 1) :
    (G.map Edge.weight).sum = (G.length : ℝ) := by
  induction G with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [hw e (by simp), ih (fun f hf => hw f (by simp [hf])), add_comm]

theorem initialMaxDegree_le_edgeCount (n : ℕ) (G : Graph)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) :
    initialMaxDegree n G ≤ (G.length : ℝ) := by
  have hdeg (u : Fin n) : degree n G u ≤ (G.length : ℝ) := by
    rw [degree_eq_incident_weight n G (fun e he =>
      ⟨(hG.2 e he).1, (hG.2 e he).2.1, (hG.2 e he).2.2.1⟩),
      incident_weight_of_unweighted (incident G u.val) (fun e he => hw e (List.mem_filter.mp he).1)]
    exact_mod_cast List.length_filter_le _ G
  have hfold (l : List ℝ) (a : ℝ) (ha : a ≤ (G.length : ℝ))
      (hl : ∀ x ∈ l, x ≤ (G.length : ℝ)) : l.foldl max a ≤ (G.length : ℝ) := by
    induction l generalizing a with
    | nil => exact ha
    | cons x xs ih =>
      exact ih _ (max_le ha (hl x (by simp))) (fun y hy => hl y (by simp [hy]))
  apply hfold _ 0 (Nat.cast_nonneg _)
  intro x hx
  obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hx
  exact hdeg u

theorem degree_of_live_supported_le_initial (n : ℕ) (G H : Graph) (v : Fin n)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (hsub : H.Sublist G) :
    degree n H v ≤ initialMaxDegree n G := by
  have hv (L : Graph) (hL : L.Sublist G) : degree n L v = ((incident L v.val).length : ℝ) := by
    rw [degree_eq_incident_weight n _ (fun e he =>
      let he' := hG.2 e (hL.subset he)
      ⟨he'.1, he'.2.1, he'.2.2.1⟩)]
    exact incident_weight_of_unweighted _ (fun e he => hw e (hL.subset (List.mem_filter.mp he).1))
  have hle : degree n H v ≤ degree n G v := by
    rw [hv H hsub, hv G (List.Sublist.refl G)]
    exact_mod_cast (hsub.filter _).length_le
  have hmem : degree n G v ∈ List.ofFn (degree n G) := List.mem_ofFn.mpr ⟨v, rfl⟩
  apply hle.trans
  unfold initialMaxDegree
  generalize (List.ofFn (degree n G)) = degrees at hmem ⊢
  have hfold (L : List ℝ) (a : ℝ) : a ≤ L.foldl max a := by
    induction L generalizing a with
    | nil => rfl
    | cons x xs ih => exact (le_max_left a x).trans (ih _)
  have ha (L : List ℝ) (a x : ℝ) (hx : x ∈ L) : x ≤ L.foldl max a := by
    induction L generalizing a with
    | nil => simp at hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | h
      · exact (le_max_right a x).trans (hfold ys _)
      · exact ih _ h
  exact ha degrees 0 _ hmem

theorem vertexCount_le_twice_edgeCount (n : ℕ) (G : Graph) (η : ℝ)
    (hctx : SamplingContext n G η) : n ≤ 2 * G.length := by
  classical
  have hn : 2 ≤ n := hctx.2.2.1
  have hConn := hctx.2.2.2.1
  let endpoints := G.flatMap (fun e => [e.u, e.v])
  have hend (u : Fin n) : u.val ∈ endpoints := by
    have hex : ∃ v : Fin n, u ≠ v := by
      let z : Fin n := ⟨0, by omega⟩
      let o : Fin n := ⟨1, by omega⟩
      by_cases h : u = z
      · refine ⟨o, ?_⟩
        rw [h]
        exact fun hzo => Nat.zero_ne_one (congrArg Fin.val hzo)
      · exact ⟨z, h⟩
    obtain ⟨v, hv⟩ := hex
    rcases (hConn u v).cases_head with h | ⟨w, hw, _⟩
    · exact (hv h).elim
    by_contra h
    have hne (e : Edge) (he : e ∈ G) : e.u ≠ u.val ∧ e.v ≠ u.val := by
      constructor <;> intro heq <;> apply h <;>
        exact List.mem_flatMap.mpr ⟨e, he, by simp [heq]⟩
    unfold pairWeights at hw
    have hzeros : G.map (fun e => if (e.u = u.val ∧ e.v = w.val) ∨
        (e.v = u.val ∧ e.u = w.val) then e.weight else 0) = G.map (fun _ => (0 : ℝ)) := by
      apply List.map_congr_left
      intro e he
      obtain ⟨h₁, h₂⟩ := hne e he
      simp [h₁, h₂]
    rw [hzeros] at hw
    simp at hw
  have hsub : Finset.range n ⊆ endpoints.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hend ⟨i, Finset.mem_range.mp hi⟩)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hlen : endpoints.length = 2 * G.length := by
    dsimp [endpoints]
    induction G with
    | nil => simp
    | cons e es ih => simp [ih]; omega
  exact hcard.trans (hlen ▸ List.toFinset_card_le endpoints)

/-- The available labels are one per initial edge and two per vertex. -/
theorem fixedTranscript_count (n m r : ℕ) (hn : n ≤ 2 * m) (hm : 5 ≤ m) :
    Fintype.card (Fin r → RefreshTranscriptOp n m) ≤ m ^ (2 * r) := by
  unfold RefreshTranscriptOp
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, pow_mul]
  apply Nat.pow_le_pow_left
  have h : m + n * 2 ≤ 5 * m := by omega
  exact h.trans (by nlinarith : 5 * m ≤ m ^ 2)

end AdaptiveRefresh.Main



open scoped BigOperators

namespace AdaptiveRefresh.Main
open RefreshReplay

theorem RefreshReplay.bounded_degreeBlocks {n : ℕ} (G : Graph) (ops : List (RefreshTranscriptOp n G.length))
    (q : RefreshReplay) (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1)
    (hsub : q.live.Sublist G) (hperm : (q.tags.map Prod.fst).Perm q.live)
    (hu : (q.tags.map Prod.snd).Nodup) (hread : ∀ i ∈ q.coordinates, i < q.next) :
    ∀ A ∈ degreeBlocks G ops q, (A.card : ℝ) ≤ initialMaxDegree n G := by
  induction ops generalizing q with
  | nil => simp [degreeBlocks]
  | cons op ops ih =>
    have hnext := ih (step G op q) (step_live_sublist G op q hsub)
      (step_tags_perm_of_valid G op q hG hsub hperm)
      (step_tags_nodup G op q hread hu) (step_coordinates_lt G op q hread)
    rw [degreeBlocks]
    split
    · intro A hA
      rcases List.mem_cons.mp hA with rfl | h
      · cases op with
        | inl k => simp [isDegree] at *
        | inr pair =>
          rcases pair with ⟨v, flag⟩
          rw [degreeBlock_card G (.inr (v, flag)) q hperm hu]
          change ((incident q.live v.val).length : ℝ) ≤ _
          have hm (e : Edge) (he : e ∈ q.live) :
              e.u < n ∧ e.v < n ∧ e.u ≠ e.v := by
            obtain ⟨h₁, h₂, h₃, _⟩ := hG.2 e (hsub.subset he)
            exact ⟨h₁, h₂, h₃⟩
          have hdeg := degree_eq_incident_weight n q.live hm v
          have hsum (L : Graph) (hL : L.Sublist G) : (L.map Edge.weight).sum = (L.length : ℝ) := by
            induction L with
            | nil => simp
            | cons e es ih =>
              have he := hw e (hL.subset (by simp))
              have hr := ih ((List.sublist_cons_self _ _).trans hL)
              simp [he, hr, add_comm]
          rw [hsum (incident q.live v.val) (List.filter_sublist.trans hsub)] at hdeg
          rw [← hdeg]
          exact degree_of_live_supported_le_initial n G q.live v hG hw hsub
      · exact hnext A h
    · exact hnext

/-- Every degree block of a realized transcript witnesses a genuine failed test. -/
theorem RealizedRefreshes.degreeTests {n : ℕ} {G : Graph} {η : ℝ} {t : ℕ}
    {S : Strategy} {ω : ℕ → ℝ} {q last : RefreshReplay} {ops : List (RefreshTranscriptOp n G.length)}
    (h : RealizedRefreshes n G η t S ω q ops last)
    (hctx : SamplingContext n G η)
    (ha : ReplayAgrees (samplingRate η (initialMaxDegree n G) G.length) ω q
      (refreshRun n G η t false S ω q.next))
    (hsub : q.live.Sublist G) (hperm : (q.tags.map Prod.fst).Perm q.live)
    (hu : (q.tags.map Prod.snd).Nodup) (hread : ∀ i ∈ q.coordinates, i < q.next) :
    let Δ := initialMaxDegree n G
    let p := samplingRate η Δ G.length
    ∀ A ∈ degreeBlocks G ops q, η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω| := by
  induction h with
  | nil => simp [degreeBlocks]
  | @cons q last op ops hRec tail ih =>
    let Δ := initialMaxDegree n G
    let p := samplingRate η Δ G.length
    have hp : 0 < p := hctx.2.2.2.2.2.2.2.1
    have hnext := (replayAgrees_step n G η t S ω q op ha hRec).1
    have htail := ih hnext (step_live_sublist G op q hsub)
      (step_tags_perm_of_valid G op q hctx.1 hsub hperm)
      (step_tags_nodup G op q hread hu) (step_coordinates_lt G op q hread)
    dsimp only at htail ⊢
    rw [degreeBlocks]
    split
    next hDegree =>
      intro A hA
      rcases List.mem_cons.mp hA with rfl | hA
      · cases op with
        | inl k => simp [isDegree] at hDegree
        | inr pair =>
          rcases pair with ⟨v, flag⟩
          let op : RefreshTranscriptOp n G.length := .inr (v, flag)
          have h₁ := hRec.degreeTest v hDegree rfl
          rw [ha.sparsifier, ha.live] at h₁
          have he := degreeTest_matches G op q v rfl p ω hp hctx.1 hctx.2.1 hsub hperm hu
          change η * p * Δ / 2 < |∑ i ∈ degreeBlock G op q, centeredTapeBit p i ω|
          rw [← he, abs_mul, abs_of_pos hp]
          have hh := mul_lt_mul_of_pos_left h₁ hp
          calc
            η * p * Δ / 2 = p * (η * Δ / 2) := by ring
            _ < _ := hh
      · exact htail A hA
    · exact htail

end AdaptiveRefresh.Main




open AdaptiveRefresh.Main AdaptiveRefresh.Main.RefreshReplay
namespace BudgetReplay
private theorem sampledBatch_cons (p : ℝ) (ω : ℕ → ℝ) (k : ℕ) (e : Edge) (es : Graph) :
    sampledBatch p ω k (e :: es) =
      (if ω k < p then [{e with weight := p⁻¹}] else []) ++ sampledBatch p ω (k + 1) es := by
  classical
  by_cases h : ω k < p <;> simp [sampledBatch, List.zipIdx_cons, h]

theorem refreshRun_flushPending (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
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


private theorem degreeChoice_degreeTest {n : ℕ} (η Δ : ℝ) (s : RefreshState n)
    (v : Fin n) (h : degreeChoice η Δ s = some v) :
    η * Δ / 2 < |degree n s.H v - degree n s.live v| := by
  classical
  unfold degreeChoice at h
  have hm := List.mem_of_head? h
  exact of_decide_eq_true (List.mem_filter.mp hm).2

/-- When a pending batch has finished, the next step either stops or records exactly
one contraction. The recorded deletion index refers to the initial edge list. -/
theorem refreshStep_recorded (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n)
    (hstop : s.stopped = false) (hpend : s.pending = [])
    (hsub : s.live.Sublist G) :
    let u := budgetRefreshStep K m n G η t false S ω i s
    (u = {s with stopped := true}) ∨
      ∃ op, RecordedRefresh G η s u op ∧ (refreshOpDeletes op = 1 → s.deletions < t) := by
  classical
  dsimp only
  simp only [budgetRefreshStep, hstop, Bool.false_eq_true, ↓reduceIte, hpend]
  cases hc : counterChoice (initialMaxDegree n G) false s with
  | some v =>
    refine Or.inr ⟨.inr (v, true), ?_, by simp [refreshOpDeletes]⟩
    constructor <;> simp [vertex, afterDeletion, isDegree,
      contract, hstop, refreshOpDeletes, refreshOpCounters]
  | none =>
    cases hv : degreeChoice η (initialMaxDegree n G) s with
    | some v =>
      refine Or.inr ⟨.inr (v, false), ?_, by simp [refreshOpDeletes]⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try simp [vertex, afterDeletion, isDegree, contract, hstop,
        refreshOpDeletes, refreshOpCounters]
      intro w hw
      have he : w = v := Fin.ext hw
      subst w
      exact degreeChoice_degreeTest η (initialMaxDegree n G) s v hv
    | none =>
      by_cases hd : t ≤ s.deletions
      · simp [hd, hpend]
      · simp only [hd, ↓reduceIte]
        generalize hresp : S (s.history.1 ++ [s.H.length] ++
          s.H.flatMap (fun e => [e.id, e.u, e.v]), s.history.2.1 ++ s.H.map Edge.weight,
          s.history.2.2) = response
        rcases response with ⟨cmd, reals⟩
        rcases cmd with _ | ⟨tag, cmd⟩
        · exact Or.inl (by simp only [hpend])
        rcases tag with _ | tag
        · exact Or.inl (by simp only [hpend])
        rcases tag with _ | tag
        swap
        · exact Or.inl (by simp only [hpend])
        rcases cmd with _ | ⟨id, cmd⟩
        · exact Or.inl (by simp only [hpend])
        rcases cmd with _ | ⟨_, _⟩
        swap
        · exact Or.inl (by simp only [hpend])
        rcases reals with _ | ⟨_, _⟩
        swap
        · exact Or.inl (by simp only [hpend])
        simp only [Nat.zero_add]
        cases hfind : s.live.find? (fun e => e.id = id) with
        | none => simp [hfind, hpend]
        | some e =>
          by_cases hu : e.u < n
          · simp only [hfind, hu, ↓reduceDIte]
            have hm : e ∈ G := hsub.subset (List.mem_of_find?_eq_some hfind)
            have heid : e.id = id := by simpa using List.find?_some hfind
            obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hm
            refine Or.inr ⟨.inl ⟨k, hk⟩, ?_, fun _ => Nat.lt_of_not_ge hd⟩
            constructor <;> simp [vertex, afterDeletion, he, heid, isDegree, contract,
              hstop, refreshOpDeletes, refreshOpCounters]
          · simp [hfind, hu, hpend]


theorem replayAgrees_initial (K m : ℕ) (n : ℕ) (G : Graph) (hne : G ≠ []) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) :
    ReplayAgrees (budgetSamplingRate K m η (initialMaxDegree n G)) ω (initial G)
      (budgetRefreshRun K m n G η t false S ω (initial G).next) := by
  have h := refreshRun_flushPending K m n G η t false S ω 0 G rfl (by simpa [budgetRefreshRun] using hne)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [initial] using h.stopped
  · simpa [initial] using h.pending
  · simpa [initial, budgetRefreshRun] using h.live
  · rw [initial_sparsifier]
    simpa [initial, budgetRefreshRun] using h.sparsifier

/-- A recorded contraction and its pending samples preserve replay agreement.
The count fields advance by the recorded operation. -/
theorem replayAgrees_step (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (q : RefreshReplay)
    (op : RefreshTranscriptOp n G.length)
    (h : ReplayAgrees (budgetSamplingRate K m η (initialMaxDegree n G)) ω q
      (budgetRefreshRun K m n G η t false S ω q.next))
    (ho : RecordedRefresh G η (budgetRefreshRun K m n G η t false S ω q.next)
      (budgetRefreshRun K m n G η t false S ω (q.next + 1)) op) :
    let s := budgetRefreshRun K m n G η t false S ω q.next
    let u := budgetRefreshRun K m n G η t false S ω (step G op q).next
    ReplayAgrees (budgetSamplingRate K m η (initialMaxDegree n G)) ω (step G op q) u ∧
      u.refreshes = s.refreshes + 1 ∧
      u.deletions = s.deletions + refreshOpDeletes op ∧
      u.counterRepairs = s.counterRepairs + refreshOpCounters op := by
  let p := budgetSamplingRate K m η (initialMaxDegree n G)
  let s := budgetRefreshRun K m n G η t false S ω q.next
  let v := budgetRefreshRun K m n G η t false S ω (q.next + 1)
  let batch := incident (afterDeletion G op q) (vertex G op)
  have hvLive : v.live = afterDeletion G op q := by
    change v.live = _
    rw [ho.live, h.live]
    cases op <;> rfl
  have hvpend : v.pending = batch := ho.pending.trans (congrArg (fun g => incident g (vertex G op)) hvLive)
  have flush := refreshRun_flushPending K m n G η t false S ω (q.next + 1) batch hvpend ho.stopped
  refine ⟨⟨flush.stopped, flush.pending, flush.live.trans hvLive, ?_⟩,
    flush.refreshes.trans ho.refreshes, flush.deletions.trans ho.deletions,
    flush.counterRepairs.trans ho.counterRepairs⟩
  change (budgetRefreshRun K m n G η t false S ω (q.next + 1 + batch.length)).H =
    RefreshReplay.sparsifier p ω (step G op q)
  rw [flush.sparsifier, ho.sparsifier, h.sparsifier, step_sparsifier]


private theorem refreshStep_bounds (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n)
    (hsub : s.live.Sublist G) (hdel : s.deletions ≤ t) :
    let u := budgetRefreshStep K m n G η t false S ω i s
    u.live.Sublist G ∧ u.deletions ≤ t ∧ s.refreshes ≤ u.refreshes ∧ s.deletions ≤ u.deletions := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | nil =>
      rcases refreshStep_recorded K m G η t S ω i s hst hpend hsub with h | ⟨op, ho, hallowed⟩
      · simp [h, hsub, hdel]
      · refine ⟨?_, ?_, by rw [ho.refreshes]; omega, by rw [ho.deletions]; omega⟩
        · rw [ho.live]
          cases op with
          | inl k => exact List.filter_sublist.trans hsub
          | inr _ => exact hsub
        · rw [ho.deletions]
          cases op with
          | inl k => have h := hallowed rfl; simp only [refreshOpDeletes]; omega
          | inr _ => simpa [refreshOpDeletes] using hdel
    | cons _ _ => simp [budgetRefreshStep, hst, hpend, hsub, hdel]
  · simp [budgetRefreshStep, hst, hsub, hdel]

theorem refreshRun_live_deletion_bounds (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := budgetRefreshRun K m n G η t false S ω i
    s.live.Sublist G ∧ s.deletions ≤ t := by
  induction i with
  | zero => simp [budgetRefreshRun]
  | succ i ih =>
    exact ⟨(refreshStep_bounds K m G η t S ω i _ ih.1 ih.2).1,
      (refreshStep_bounds K m G η t S ω i _ ih.1 ih.2).2.1⟩

theorem refreshRun_refreshes_monotone (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) :
    Monotone (fun i => (budgetRefreshRun K m n G η t false S ω i).refreshes) := by
  apply monotone_nat_of_le_succ
  intro i
  have h := refreshRun_live_deletion_bounds K m n G η t S ω i
  exact (refreshStep_bounds K m G η t S ω i _ h.1 h.2).2.2.1

theorem deletion_monotone (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) :
    Monotone (fun i => (budgetRefreshRun K m n G η t false S ω i).deletions) := by
  apply monotone_nat_of_le_succ
  intro i
  have h := refreshRun_live_deletion_bounds K m n G η t S ω i
  exact (refreshStep_bounds K m G η t S ω i _ h.1 h.2).2.2.2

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

/-- A real execution follows each recorded operation of the fixed transcript. -/
inductive RealizedRefreshes (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) :
    RefreshReplay → List (RefreshTranscriptOp n G.length) → RefreshReplay → Prop where
  | nil (q : RefreshReplay) : RealizedRefreshes K m n G η t S ω q [] q
  | cons {q last : RefreshReplay} {op : RefreshTranscriptOp n G.length} {ops}
      (recorded : RecordedRefresh G η (budgetRefreshRun K m n G η t false S ω q.next)
        (budgetRefreshRun K m n G η t false S ω (q.next + 1)) op)
      (tail : RealizedRefreshes K m n G η t S ω (step G op q) ops last) :
      RealizedRefreshes K m n G η t S ω q (op :: ops) last

theorem exists_realizedRefreshes (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (j r : ℕ) (q : RefreshReplay)
    (ha : ReplayAgrees (budgetSamplingRate K m η (initialMaxDegree n G)) ω q
      (budgetRefreshRun K m n G η t false S ω q.next))
    (hr : (budgetRefreshRun K m n G η t false S ω q.next).refreshes + r ≤
      (budgetRefreshRun K m n G η t false S ω j).refreshes)
    (hstart : (budgetRefreshRun K m n G η t false S ω q.next).deletions ≤ (budgetRefreshRun K m n G η t false S ω j).deletions) :
    ∃ ops last, ops.length = r ∧ RealizedRefreshes K m n G η t S ω q ops last ∧ (budgetRefreshRun K m n G η t false S ω last.next).deletions ≤ (budgetRefreshRun K m n G η t false S ω j).deletions := by
  induction r generalizing q with
  | zero => exact ⟨[], q, rfl, .nil q,hstart⟩
  | succ r ih =>
    let s := budgetRefreshRun K m n G η t false S ω q.next
    have hj : q.next + 1 ≤ j := by
      by_contra h
      have hle : j ≤ q.next := by omega
      have hMono : (budgetRefreshRun K m n G η t false S ω j).refreshes ≤
          (budgetRefreshRun K m n G η t false S ω q.next).refreshes :=
        refreshRun_refreshes_monotone K m n G η t S ω hle
      omega
    have hsub := (refreshRun_live_deletion_bounds K m n G η t S ω q.next).1
    have hrec := refreshStep_recorded K m G η t S ω q.next s ha.stopped ha.pending hsub
    change (budgetRefreshRun K m n G η t false S ω (q.next + 1) = {s with stopped := true}) ∨
      ∃ op, RecordedRefresh G η s (budgetRefreshRun K m n G η t false S ω (q.next + 1)) op ∧
        (refreshOpDeletes op = 1 → s.deletions < t) at hrec
    rcases hrec with hstop | ⟨op, hRec, _⟩
    · have hst : (budgetRefreshRun K m n G η t false S ω (q.next + 1)).stopped = true := by rw [hstop]
      have he := refreshRun_eq_of_stopped K m n G η t S ω _ _ hj hst
      rw [hstop] at he
      have hk := congrArg RefreshState.refreshes he
      change (budgetRefreshRun K m n G η t false S ω j).refreshes = s.refreshes at hk
      change s.refreshes + (r + 1) ≤ _ at hr
      omega
    · obtain ⟨hAgree, hNext, hdel, _⟩ := replayAgrees_step K m n G η t S ω q op ha hRec
      have hk : (budgetRefreshRun K m n G η t false S ω (step G op q).next).refreshes + r ≤
          (budgetRefreshRun K m n G η t false S ω j).refreshes := by rw [hNext]; omega
      obtain ⟨ops, last, hlen, ht, hd⟩ := ih (step G op q) hAgree hk (by
        rw [hdel, ← hRec.deletions]; exact deletion_monotone K m n G η t S ω hj)
      exact ⟨op :: ops, last, by simp [hlen], .cons hRec ht,hd⟩

/-- Replaying all realized operations accounts for every refresh, classified by kind. -/
theorem RealizedRefreshes.counts {K m n : ℕ} {G : Graph} {η : ℝ} {t : ℕ}
    {S : Strategy} {ω : ℕ → ℝ} {q last : RefreshReplay} {ops : List (RefreshTranscriptOp n G.length)}
    (h : RealizedRefreshes K m n G η t S ω q ops last)
    (ha : ReplayAgrees (budgetSamplingRate K m η (initialMaxDegree n G)) ω q
      (budgetRefreshRun K m n G η t false S ω q.next)) :
    let a := budgetRefreshRun K m n G η t false S ω q.next
    let b := budgetRefreshRun K m n G η t false S ω last.next
    b.refreshes = a.refreshes + ops.length ∧
    b.deletions + b.counterRepairs + (degreeBlocks G ops q).length =
      a.deletions + a.counterRepairs + ops.length := by
  induction h with
  | nil q => simp [degreeBlocks]
  | @cons q last op ops hRec tail ih =>
    obtain ⟨ha', hr, hd, hc⟩ := replayAgrees_step K m n G η t S ω q op ha hRec
    have hh := ih ha'
    dsimp only at hh ⊢
    rcases hh with ⟨hR, hKinds⟩
    constructor
    · simp only [List.length_cons]
      omega
    · rw [hd, hc] at hKinds
      simp only [List.length_cons, degreeBlocks]
      cases op with
      | inl k => simp [isDegree, refreshOpDeletes, refreshOpCounters] at hKinds ⊢; omega
      | inr pair =>
        rcases pair with ⟨v, b⟩
        cases b <;> simp [isDegree, refreshOpDeletes, refreshOpCounters] at hKinds ⊢ <;> omega


theorem RealizedRefreshes.degreeTests {K m n : ℕ} {G : Graph} {η : ℝ} {t : ℕ}
    {S : Strategy} {ω : ℕ → ℝ} {q last : RefreshReplay} {ops : List (RefreshTranscriptOp n G.length)}
    (h : RealizedRefreshes K m n G η t S ω q ops last)
    (hg : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (hp0 : 0 < budgetSamplingRate K m η (initialMaxDegree n G))
    (ha : ReplayAgrees (budgetSamplingRate K m η (initialMaxDegree n G)) ω q
      (budgetRefreshRun K m n G η t false S ω q.next))
    (hsub : q.live.Sublist G) (hperm : (q.tags.map Prod.fst).Perm q.live)
    (hu : (q.tags.map Prod.snd).Nodup) (hread : ∀ i ∈ q.coordinates, i < q.next) :
    let Δ := initialMaxDegree n G
    let p := budgetSamplingRate K m η Δ
    ∀ A ∈ degreeBlocks G ops q, η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω| := by
  induction h with
  | nil => simp [degreeBlocks]
  | @cons q last op ops hRec tail ih =>
    let Δ := initialMaxDegree n G
    let p := budgetSamplingRate K m η Δ
    have hp : 0 < p := hp0
    have hnext := (replayAgrees_step K m n G η t S ω q op ha hRec).1
    have htail := ih hnext (step_live_sublist G op q hsub)
      (step_tags_perm_of_valid G op q hg hsub hperm)
      (step_tags_nodup G op q hread hu) (step_coordinates_lt G op q hread)
    dsimp only at htail ⊢
    rw [degreeBlocks]
    split
    next hDegree =>
      intro A hA
      rcases List.mem_cons.mp hA with rfl | hA
      · cases op with
        | inl k => simp [isDegree] at hDegree
        | inr pair =>
          rcases pair with ⟨v, flag⟩
          let op : RefreshTranscriptOp n G.length := .inr (v, flag)
          have h₁ := hRec.degreeTest v hDegree rfl
          rw [ha.sparsifier, ha.live] at h₁
          have he := degreeTest_matches G op q v rfl p ω hp hg hw hsub hperm hu
          change η * p * Δ / 2 < |∑ i ∈ degreeBlock G op q, centeredTapeBit p i ω|
          rw [← he, abs_mul, abs_of_pos hp]
          have hh := mul_lt_mul_of_pos_left h₁ hp
          calc
            η * p * Δ / 2 = p * (η * Δ / 2) := by ring
            _ < _ := hh
      · exact htail A hA
    · exact htail


end BudgetReplay


open AdaptiveRefresh.Main AdaptiveRefresh.Main.RefreshReplay
namespace BudgetReplay

def endpointIds (G : Graph) : List ℕ := G.flatMap (fun e => [e.u,e.v])

private theorem endpoint_len (G : Graph) : (endpointIds G).length = 2*G.length := by
  induction G with
  | nil => rfl
  | cons e es ih => simp [endpointIds] at ih ⊢; omega

private theorem filter_empty {α : Type*} {L : List α} {p : α → Bool}
    (h : ∀ x ∈ L, p x = false) : L.filter p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨hm,hp⟩ := List.mem_filter.mp hx
  simp [h x hm] at hp

private theorem inactive_action {n : ℕ} (G : Graph) (q : RefreshReplay)
    (hl : q.live.Sublist G) (ht : (q.tags.map Prod.fst).Perm q.live)
    (v : Fin n) (hv : v.val ∉ endpointIds G) (flag : Bool) :
    let op : RefreshTranscriptOp n G.length := .inr (v,flag)
    step G op q = ⟨q.live,q.tags,q.next+1⟩ ∧ degreeBlock G op q = ∅ := by
  have hnone (e : Edge) (he : e ∈ q.live) : ¬ (e.u = v.val ∨ e.v = v.val) := by
    intro h
    apply hv
    exact List.mem_flatMap.mpr ⟨e,hl.subset he,by simpa [eq_comm] using h⟩
  have htag (x : Edge × ℕ) (hx : x ∈ q.tags) : onVertex v.val x.1 = false := by
    have hm := ht.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) hx)
    simp [onVertex,hnone _ hm]
  have hi : incident q.live v.val = [] := filter_empty (fun e he => by simp [hnone e he])
  have hf : q.tags.filter (fun x => !onVertex v.val x.1) = q.tags :=
    List.filter_eq_self.mpr (fun x hx => by simp [htag x hx])
  have hz := filter_empty htag
  simp [step, degreeBlock, afterDeletion, vertex, hi, hf, hz]

/-- Every abstract transcript has a representative over endpoint labels and
one extra label representing all isolated vertices. -/
theorem bounded_transcript_image {n : ℕ} (G : Graph) (hg : ValidGraph n G)
    (r M : ℕ) (hm : G.length ≤ M) (hM : 7 ≤ M) :
    (Finset.univ.image (fun f : Fin r → RefreshTranscriptOp n G.length =>
      degreeBlocks G (List.ofFn f) (initial G))).card ≤ M^(2*r) := by
  classical
  let E := Finset.univ.filter (fun v : Fin n => v.val ∈ endpointIds G)
  have hecard : E.card ≤ 2*G.length := by
    have hsub : E.image Fin.val ⊆ (endpointIds G).toFinset := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hcard
    exact hcard.trans ((List.toFinset_card_le _).trans (endpoint_len G).le)
  let extra : Finset (Fin n) := if h : ∃ v : Fin n, v ∉ E then {h.choose} else ∅
  let V := E ∪ extra
  have hextra : extra.card ≤ 1 := by dsimp [extra]; split <;> simp
  have hvc : V.card ≤ 2*G.length+1 := (Finset.card_union_le ..).trans (Nat.add_le_add hecard hextra)
  let normV (v : Fin n) : ↥V :=
    if hv : v ∈ E then ⟨v, Finset.mem_union_left _ hv⟩ else
      let h : ∃ w : Fin n, w ∉ E := ⟨v,hv⟩
      ⟨h.choose, Finset.mem_union_right _ (by simp [extra,h])⟩
  let norm (op : RefreshTranscriptOp n G.length) : RefreshTranscriptOp n G.length :=
    op.map id (fun z => ((normV z.1).val,z.2))
  have hnorm (q : RefreshReplay) (hl : q.live.Sublist G)
      (ht : (q.tags.map Prod.fst).Perm q.live) (op : RefreshTranscriptOp n G.length) :
      step G (norm op) q = step G op q ∧ degreeBlock G (norm op) q = degreeBlock G op q ∧
        isDegree (norm op) = isDegree op := by
    cases op with
    | inl k => exact ⟨rfl,rfl,rfl⟩
    | inr z =>
      obtain ⟨v,f⟩ := z
      by_cases hv : v ∈ E
      · simp [norm,normV,hv]
      · have h : ∃ w : Fin n, w ∉ E := ⟨v,hv⟩
        have hne (w : Fin n) (hw : w ∉ E) : w.val ∉ endpointIds G := by simpa [E] using hw
        have ha := inactive_action G q hl ht v (hne v hv) f
        have hb := inactive_action G q hl ht h.choose (hne _ h.choose_spec) f
        simpa [norm,normV,hv,isDegree] using And.intro (hb.1.trans ha.1.symm) (And.intro (hb.2.trans ha.2.symm) (show (!f) = (!f) from rfl))
  have heq (ops : List (RefreshTranscriptOp n G.length)) (q : RefreshReplay)
      (hl : q.live.Sublist G) (ht : (q.tags.map Prod.fst).Perm q.live) :
      degreeBlocks G (ops.map norm) q = degreeBlocks G ops q := by
    induction ops generalizing q with
    | nil => rfl
    | cons op ops ih =>
      obtain ⟨h1,h2,h3⟩ := hnorm q hl ht op
      simp only [List.map_cons,degreeBlocks,h1,h2,h3,ih _ (step_live_sublist G op q hl) (step_tags_perm_of_valid G op q hg hl ht)]
  let Op := Fin G.length ⊕ (↥V × Bool)
  let dec (op : Op) : RefreshTranscriptOp n G.length := op.map id (fun z => (z.1.val,z.2))
  let enc (op : RefreshTranscriptOp n G.length) : Op := op.map id (fun z => (normV z.1,z.2))
  let cand := Finset.univ.image (fun g : Fin r → Op => degreeBlocks G ((List.ofFn g).map dec) (initial G))
  have hsub : Finset.univ.image (fun f : Fin r → RefreshTranscriptOp n G.length => degreeBlocks G (List.ofFn f) (initial G)) ⊆ cand := by
    intro bs hb
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.mem_image.mpr
    refine ⟨fun i => enc (f i),Finset.mem_univ _,?_⟩
    have hh : List.map dec (List.ofFn (fun i => enc (f i))) = (List.ofFn f).map norm := by
      rw [List.map_ofFn,List.map_ofFn]
      congr 1
      funext i
      change dec (enc (f i)) = norm (f i)
      cases f i <;> rfl
    rw [hh]
    exact heq _ _ (List.Sublist.refl _) (by simp [initial,List.zipIdx_map_fst])
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,pow_mul]
  apply Nat.pow_le_pow_left
  change Fintype.card (Fin G.length ⊕ (↥V × Bool)) ≤ _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
  nlinarith

end BudgetReplay



open AdaptiveRefresh.Main
namespace BudgetAnalysis
private lemma le_foldl_max (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact le_trans (le_max_left a b) (ih (max a b))

private lemma mem_le_foldl_max {l : List ℝ} {x a : ℝ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons b bs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max bs (max a x))
    · exact ih hx

private lemma degree_le_initialMaxDegree (n : ℕ) (G : Graph) (u : Fin n) :
    degree n G u ≤ initialMaxDegree n G := by
  apply mem_le_foldl_max
  exact List.mem_ofFn.mpr ⟨u, rfl⟩

private lemma pairWeights_sum_eq_incident_length (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v ∧ e.weight = 1) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).length : ℝ) := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v ∧ f.weight = 1 :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv, hw⟩
      rw [hw]
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then (1 : ℝ) else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then (1 : ℝ) else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]

private lemma incident_length_le_initialMaxDegree (n : ℕ) (G : Graph)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (u : Fin n) :
    ((incident G u.val).length : ℝ) ≤ initialMaxDegree n G := by
  have h1 : ((incident G u.val).length : ℝ) = degree n G u := by
    symm
    exact pairWeights_sum_eq_incident_length n G
      (fun e he =>
        let ⟨hu, hv, huv, _⟩ := hG.2 e he
        ⟨hu, hv, huv, hw e he⟩) u
  rw [h1]
  exact degree_le_initialMaxDegree n G u

private lemma sum_ite_val_le {n : ℕ} (v : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ w : Fin n, if w.val = v then c else 0) ≤ c := by
  by_cases hv : v < n
  · have hcongr : (∑ w : Fin n, if w.val = v then c else 0) =
        ∑ w : Fin n, if w = ⟨v, hv⟩ then c else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [Fin.ext_iff]
    rw [hcongr]
    simp
  · have hzero : ∀ w : Fin n, (if w.val = v then c else 0) = 0 := by
      intro w
      simp [Nat.ne_of_lt (lt_of_lt_of_le w.isLt (Nat.le_of_not_lt hv))]
    simp [hzero, hc]

private lemma sum_function_update_zero {n : ℕ} (f : Fin n → ℝ) (u : Fin n) :
    (∑ w : Fin n, Function.update f u 0 w) + f u = ∑ w : Fin n, f w := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update f u 0) (Finset.mem_univ u)]
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)]
  have hrest : ∑ w ∈ Finset.univ.erase u, Function.update f u 0 w =
      ∑ w ∈ Finset.univ.erase u, f w := by
    refine Finset.sum_congr rfl fun w hw => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hw) 0 f
  rw [Function.update_self, hrest]
  ring

private lemma contract_invariant {n : ℕ} (G : Graph) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hinc : ∀ u : Fin n, ((incident G u.val).length : ℝ) ≤ Δ)
    (u : Fin n) (isCounter : Bool) (x : ℝ) (s : RefreshState n)
    (hs_live : s.live.Sublist G)
    (hs_nonneg : ∀ w : Fin n, 0 ≤ s.estimated w)
    (hs_inv : (∑ w : Fin n, s.estimated w) + 8 * Δ * (s.counterRepairs : ℝ) ≤ Δ * (s.refreshes : ℝ))
    (hcost : isCounter = true → 8 * Δ ≤ s.estimated u) :
    let s' := contract u isCounter false x s
    s'.live.Sublist G ∧
      (∀ w : Fin n, 0 ≤ s'.estimated w) ∧
      (∑ w : Fin n, s'.estimated w) + 8 * Δ * (s'.counterRepairs : ℝ) ≤ Δ * (s'.refreshes : ℝ) := by
  dsimp only [contract]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hs_live, ?_, ?_⟩
  · intro w
    have hac : 0 ≤ Function.update s.estimated u 0 w := by
      by_cases hw : w = u
      · subst hw; simp
      · simp [Function.update_of_ne hw, hs_nonneg w]
    cases incidentDraw (incident s.live u.val) x with
    | none => exact hac
    | some e =>
      dsimp only
      have hadd : (0 : ℝ) ≤ if w.val = (if e.u = u.val then e.v else e.u)
          then ((incident s.live u.val).length : ℝ) else 0 := by
        split_ifs <;> positivity
      exact add_nonneg hac hadd
  · have hE : ((incident s.live u.val).length : ℝ) ≤ Δ := by
      have hsub : (incident s.live u.val).Sublist (incident G u.val) :=
        hs_live.filter _
      exact le_trans (Nat.cast_le.mpr hsub.length_le) (hinc u)
    have hsum_ac : (∑ w : Fin n, Function.update s.estimated u 0 w) =
        (∑ w : Fin n, s.estimated w) - s.estimated u := by
      linarith [sum_function_update_zero s.estimated u]
    have hsum_est :
        (∑ w : Fin n,
          (match incidentDraw (incident s.live u.val) x with
          | none => Function.update s.estimated u 0
          | some e =>
            fun w => Function.update s.estimated u 0 w +
              if w.val = (if e.u = u.val then e.v else e.u)
              then ((incident s.live u.val).length : ℝ) else 0) w) ≤
          (∑ w : Fin n, s.estimated w) - s.estimated u + Δ := by
      cases hdraw : incidentDraw (incident s.live u.val) x with
      | none =>
        dsimp only
        rw [hsum_ac]
        linarith
      | some e =>
        dsimp only
        rw [Finset.sum_add_distrib, hsum_ac]
        have h1 : (∑ w : Fin n,
            if w.val = (if e.u = u.val then e.v else e.u)
            then ((incident s.live u.val).length : ℝ) else 0) ≤
            ((incident s.live u.val).length : ℝ) :=
          sum_ite_val_le _ _ (Nat.cast_nonneg _)
        linarith
    cases isCounter
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_zero]
      have hu : 0 ≤ s.estimated u := hs_nonneg u
      calc
        (∑ w : Fin n,
          (match incidentDraw (incident s.live u.val) x with
          | none => Function.update s.estimated u 0
          | some e =>
            fun w => Function.update s.estimated u 0 w +
              if w.val = (if e.u = u.val then e.v else e.u)
              then ((incident s.live u.val).length : ℝ) else 0) w) +
            8 * Δ * (s.counterRepairs : ℝ)
          ≤ ((∑ w : Fin n, s.estimated w) - s.estimated u + Δ) +
              8 * Δ * (s.counterRepairs : ℝ) := add_le_add hsum_est le_rfl
        _ ≤ (∑ w : Fin n, s.estimated w) + 8 * Δ * (s.counterRepairs : ℝ) + Δ := by linarith
        _ ≤ Δ * (s.refreshes : ℝ) + Δ := add_le_add hs_inv le_rfl
        _ = Δ * ((s.refreshes : ℝ) + 1) := by ring
    · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hu : 8 * Δ ≤ s.estimated u := hcost rfl
      calc
        (∑ w : Fin n,
          (match incidentDraw (incident s.live u.val) x with
          | none => Function.update s.estimated u 0
          | some e =>
            fun w => Function.update s.estimated u 0 w +
              if w.val = (if e.u = u.val then e.v else e.u)
              then ((incident s.live u.val).length : ℝ) else 0) w) +
            8 * Δ * ((s.counterRepairs : ℝ) + 1)
          ≤ ((∑ w : Fin n, s.estimated w) - s.estimated u + Δ) +
              8 * Δ * ((s.counterRepairs : ℝ) + 1) := add_le_add hsum_est le_rfl
        _ ≤ (∑ w : Fin n, s.estimated w) + 8 * Δ * (s.counterRepairs : ℝ) + Δ := by linarith
        _ ≤ Δ * (s.refreshes : ℝ) + Δ := add_le_add hs_inv le_rfl
        _ = Δ * ((s.refreshes : ℝ) + 1) := by ring

private lemma refreshRun_invariant (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (hdpos : 0 < initialMaxDegree n G) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := budgetRefreshRun K m n G η t false S ω i
    let Δ := initialMaxDegree n G
    s.live.Sublist G ∧
      (∀ w : Fin n, 0 ≤ s.estimated w) ∧
      (∑ w : Fin n, s.estimated w) + 8 * Δ * (s.counterRepairs : ℝ) ≤ Δ * (s.refreshes : ℝ) := by
  have hΔ : 0 ≤ initialMaxDegree n G := le_of_lt hdpos
  have hinc : ∀ u : Fin n, ((incident G u.val).length : ℝ) ≤ initialMaxDegree n G :=
    incident_length_le_initialMaxDegree n G hG hw
  induction i with
  | zero =>
    simp [budgetRefreshRun]
  | succ i ih =>
    rcases ih with ⟨ih_live, ih_nonneg, ih_inv⟩
    dsimp only [budgetRefreshRun]
    set s := budgetRefreshRun K m n G η t false S ω i
    dsimp only [budgetRefreshStep]
    by_cases hstop : s.stopped = true
    · simp [hstop, ih_live, ih_nonneg, ih_inv]
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      cases hpend : s.pending with
      | cons e es =>
        simp [ih_live, ih_nonneg, ih_inv]
      | nil =>
        dsimp only
        cases hcc : counterChoice (initialMaxDegree n G) false s with
        | some u =>
          dsimp only
          refine contract_invariant G (initialMaxDegree n G) hΔ hinc u true (ω i) s
            ih_live ih_nonneg ih_inv ?_
          intro _
          have hmem : u ∈ (List.finRange n).filter
              (fun u => 8 * initialMaxDegree n G ≤ s.estimated u ∧ ∀ v, s.estimated v ≤ s.estimated u) := by
            have := List.mem_of_mem_head? hcc
            simpa [counterChoice] using this
          have hf := (List.mem_filter.mp hmem).2
          simp only [decide_eq_true_eq] at hf
          exact hf.1
        | none =>
          dsimp only
          cases hdc : degreeChoice η (initialMaxDegree n G) s with
          | some u =>
            dsimp only
            exact contract_invariant G (initialMaxDegree n G) hΔ hinc u false (ω i) s
              ih_live ih_nonneg ih_inv (by intro h; cases h)
          | none =>
            dsimp only
            split_ifs with hdel
            · exact ⟨ih_live, ih_nonneg, ih_inv⟩
            · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                  s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
              | mk fst snd =>
                cases fst with
                | nil => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                | cons a as =>
                  cases a with
                  | zero => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                  | succ k =>
                    cases k with
                    | succ _ => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                    | zero =>
                      cases as with
                      | nil => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                      | cons id bs =>
                        cases bs with
                        | cons _ _ => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                        | nil =>
                          cases snd with
                          | cons _ _ => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                          | nil =>
                            simp only [Nat.zero_add]
                            cases hfind : s.live.find? (fun e => e.id = id) with
                            | none => exact ⟨ih_live, ih_nonneg, ih_inv⟩
                            | some e =>
                              dsimp only
                              split_ifs with hu
                              · have hs'_live : (s.live.filter (fun e => e.id ≠ id)).Sublist G :=
                                  (List.filter_sublist).trans ih_live
                                let s' : RefreshState n := { s with live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1, history := (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]) ++ [1, id], s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) }
                                exact contract_invariant G (initialMaxDegree n G) hΔ hinc
                                  ⟨e.u, hu⟩ false (ω i) s'
                                  hs'_live ih_nonneg ih_inv (by intro h; cases h)
                              · exact ⟨ih_live, ih_nonneg, ih_inv⟩

theorem counter_repairs (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (hdpos : 0 < initialMaxDegree n G) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    8 * ((budgetRefreshRun K m n G η t false S ω i).counterRepairs : ℝ) ≤ (budgetRefreshRun K m n G η t false S ω i).refreshes := by
  have hinv := refreshRun_invariant K m n G η t hG hw hdpos S ω i
  rcases hinv with ⟨_, hnonneg, hpot⟩
  have hsum : 0 ≤ ∑ w : Fin n, (budgetRefreshRun K m n G η t false S ω i).estimated w :=
    Finset.sum_nonneg fun w _ => hnonneg w
  have hΔ : 0 < initialMaxDegree n G := hdpos
  have hmul : initialMaxDegree n G * (8 * ((budgetRefreshRun K m n G η t false S ω i).counterRepairs : ℝ)) ≤
      initialMaxDegree n G * ((budgetRefreshRun K m n G η t false S ω i).refreshes : ℝ) := by
    linarith
  exact le_of_mul_le_mul_left hmul hΔ

private theorem maxDegree_pos (n : ℕ) (G : Graph) (hg : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) (hne : G ≠ []) : 0 < initialMaxDegree n G := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil G hne
  let v : Fin n := ⟨e.u, (hg.2 e he).1⟩
  have hm : e ∈ incident G v := List.mem_filter.mpr ⟨he, by simp [v]⟩
  have hpos := List.length_pos_of_mem hm
  exact (Nat.cast_pos.mpr hpos).trans_le (incident_length_le_initialMaxDegree n G hg hw v)


end BudgetAnalysis

open AdaptiveRefresh.Main.RefreshReplay
private theorem budget_prefix_transcript_cover (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (hK : 1 ≤ K) (hη : 0 < η) (hu : η < 1/2) (hg : ValidGraph n G)
    (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1) (hne : G ≠ [])
    (hs : budgetSamplingRate K m η (initialMaxDegree n G) < 1) :
    let Δ := initialMaxDegree n G
    let p := budgetSamplingRate K m η Δ
    ∀ j ≤ m, ∃ family : Finset (List (Finset ℕ)),
      family.card ≤ (max 2 m)^(2*(2*j+3)) ∧
      (∀ bs ∈ family, 2*j+3-j-(2*j+3)/8 ≤ bs.length ∧ bs.Pairwise Disjoint ∧
        ∀ A ∈ bs, (A.card : ℝ) ≤ Δ) ∧
      ∀ (ω : ℕ → ℝ), (∃ i, let s := budgetRefreshRun K m n G η T false S ω i
        s.deletions = j ∧ 2*j+3 < s.refreshes) →
        ∃ bs ∈ family, ∀ A ∈ bs,
          η*p*Δ/2 < |∑ i ∈ A, if ω i < p then 1-p else 0-p| := by
  classical
  dsimp only
  intro j hjm
  have hdpos := BudgetAnalysis.maxDegree_pos n G hg hw hne
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  have hkreal : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hp0 : 0 < p := lt_min (by norm_num) (by dsimp [Δ]; positivity)
  have hrate : η^2*p*Δ = 10000*(K:ℝ)*(1+((max 2 m).log2:ℝ))^2 := by
    have raw : 10^4*(K:ℝ)*Δ⁻¹*η⁻¹^2*(1+((max 2 m).log2:ℝ))^2 < 1 := by
      simpa [budgetSamplingRate,Δ] using hs
    dsimp [p,budgetSamplingRate]
    rw [min_eq_right raw.le]
    field_simp [hη.ne',show Δ ≠ 0 from hdpos.ne'] <;> ring
  have hbig : 7 ≤ max 2 m := by
    have hdelta := initialMaxDegree_le_edgeCount n G hg hw
    have hu2 : η^2 ≤ 1 := by nlinarith
    have hlo : (1:ℝ) ≤ (1+((max 2 m).log2:ℝ))^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (max 2 m).log2,sq_nonneg (((max 2 m).log2:ℝ))]
    have hhi : η^2*p*Δ ≤ Δ := by
      calc
        _ ≤ 1*1*Δ := by gcongr <;> first | exact hs.le | exact hdpos.le
        _ = _ := by ring
    have hlow : 10000*1*1 ≤ (10000:ℝ)*(K:ℝ)*(1+((max 2 m).log2:ℝ))^2 := by gcongr
    have hlen : (7:ℝ) ≤ G.length := by dsimp [Δ] at hhi hrate; linarith
    exact (show 7 ≤ G.length by exact_mod_cast hlen).trans (hm.trans (le_max_right _ _))
  let r := 2 * j + 3
  let b := r - j - r / 8
  let q := initial G
  let encode (f : Fin r → RefreshTranscriptOp n G.length) := degreeBlocks G (List.ofFn f) q
  let candidates := (Finset.univ.image encode).filter (fun blocks => b ≤ blocks.length)
  have hperm : (q.tags.map Prod.fst).Perm q.live := by simp [q, initial, List.zipIdx_map_fst]
  have hu : (q.tags.map Prod.snd).Nodup := List.nodup_zipIdx_map_snd G
  have hread := initial_coordinates_lt G
  refine ⟨candidates, ?_, ?_, ?_⟩
  · calc
      candidates.card ≤ (Finset.univ.image encode).card := Finset.card_filter_le _ _
      _ ≤ (max 2 m) ^ (2*r) := BudgetReplay.bounded_transcript_image G hg r (max 2 m) (hm.trans (le_max_right _ _)) hbig
  · intro blocks h
    change blocks ∈ candidates at h
    obtain ⟨himg, hlen⟩ := Finset.mem_filter.mp h
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp himg
    exact ⟨hlen, initial_pairwise_degreeBlocks G (List.ofFn f),
      bounded_degreeBlocks G (List.ofFn f) q hg hw (List.Sublist.refl G) hperm hu hread⟩
  · intro ω hBad
    obtain ⟨i, hdi, hj⟩ := hBad
    have ha := BudgetReplay.replayAgrees_initial K m n G hne η T S ω
    have hflush := BudgetReplay.refreshRun_flushPending K m n G η T false S ω 0 G rfl (by simpa [budgetRefreshRun] using hne)
    let a := budgetRefreshRun K m n G η T false S ω q.next
    have hR0 : a.refreshes = 0 := by simpa [a, q, initial, budgetRefreshRun] using hflush.refreshes
    have hD0 : a.deletions = 0 := by simpa [a, q, initial, budgetRefreshRun] using hflush.deletions
    have hC0 : a.counterRepairs = 0 := by simpa [a, q, initial, budgetRefreshRun] using hflush.counterRepairs
    have hr : a.refreshes + r ≤ (budgetRefreshRun K m n G η T false S ω i).refreshes := by
      rw [hR0, zero_add]; exact hj.le
    obtain ⟨ops, last, hlen, ht, hlast⟩ := BudgetReplay.exists_realizedRefreshes K m n G η T S ω i r q ha hr (by change a.deletions ≤ _; rw [hD0]; omega)
    let z := budgetRefreshRun K m n G η T false S ω last.next
    obtain ⟨hR, hKinds⟩ := ht.counts ha
    change z.refreshes = a.refreshes + ops.length at hR
    change z.deletions + z.counterRepairs + (degreeBlocks G ops q).length =
      a.deletions + a.counterRepairs + ops.length at hKinds
    rw [hR0, hlen, zero_add] at hR
    rw [hD0, hC0, hlen, zero_add, zero_add] at hKinds
    have hdel : z.deletions ≤ j := hdi ▸ hlast
    have hcounter : 8 * z.counterRepairs ≤ r := by
      have h := BudgetAnalysis.counter_repairs K m n G η T hg hw hdpos S ω last.next
      change 8 * (z.counterRepairs : ℝ) ≤ (z.refreshes : ℝ) at h
      rw [hR] at h
      exact_mod_cast h
    have hN : b ≤ (degreeBlocks G ops q).length := by dsimp [b]; omega
    let f (i : Fin r) : RefreshTranscriptOp n G.length := ops[i.val]'(by omega)
    have hf : List.ofFn f = ops := by
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro i hi hi'
        simp only [List.getElem_ofFn, f]
    refine ⟨degreeBlocks G ops q, ?_, ?_⟩
    · change degreeBlocks G ops q ∈ candidates
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩, hN⟩
      change degreeBlocks G (List.ofFn f) q = degreeBlocks G ops q
      rw [hf]
    · have h := ht.degreeTests hg hw hp0 ha (List.Sublist.refl G) hperm hu hread
      simpa only [centeredTapeBit] using h





open scoped Matrix.Norms.L2Operator
open MeasureTheory AdaptiveRefresh.Main
set_option autoImplicit false
namespace BudgetAnalysis
private lemma length_filter_ne_lt {l : List Edge} {e : Edge} {id : ℕ}
    (hfind : l.find? (fun x => x.id = id) = some e) :
    (l.filter (fun x => x.id ≠ id)).length + 1 ≤ l.length := by
  have he_mem : e ∈ l := List.mem_of_find?_eq_some hfind
  have he_id : e.id = id := by simpa using List.find?_some hfind
  induction l with
  | nil => cases he_mem
  | cons a as ih =>
    simp only [List.mem_cons] at he_mem
    by_cases ha : a.id = id
    · simp only [List.filter_cons, ne_eq, ha, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      have hle := List.length_filter_le (fun x : Edge => decide ¬x.id = id) as
      omega
    · rcases he_mem with rfl | has
      · exact False.elim (ha he_id)
      · have hfind' : as.find? (fun x => x.id = id) = some e := by
          simpa [List.find?_cons, ha] using hfind
        have ih' := ih hfind' has
        simp only [ne_eq] at ih'
        simp only [List.filter_cons, ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte,
          List.length_cons]
        omega

private lemma refreshRun_eq_min_length (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    budgetRefreshRun K m n G η t false S ω i = budgetRefreshRun K m n G η (min t G.length) false S ω i ∧
      (budgetRefreshRun K m n G η t false S ω i).deletions +
        (budgetRefreshRun K m n G η t false S ω i).live.length ≤ G.length ∧
      (budgetRefreshRun K m n G η t false S ω i).live.Sublist G := by
  induction i with
  | zero =>
    simp [budgetRefreshRun]
  | succ i ih =>
    rcases ih with ⟨ih_eq, ih_del, ih_live⟩
    dsimp only [budgetRefreshRun]
    rw [← ih_eq]
    set s := budgetRefreshRun K m n G η t false S ω i
    dsimp only [budgetRefreshStep]
    by_cases hstop : s.stopped = true
    · simp [hstop, ih_del, ih_live]
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      cases hpend : s.pending with
      | cons e es =>
        simp [ih_del, ih_live]
      | nil =>
        dsimp only
        cases hcc : counterChoice (initialMaxDegree n G) false s with
        | some u =>
          dsimp only [contract]
          exact ⟨rfl, ih_del, ih_live⟩
        | none =>
          dsimp only
          cases hdc : degreeChoice η (initialMaxDegree n G) s with
          | some u =>
            dsimp only [contract]
            exact ⟨rfl, ih_del, ih_live⟩
          | none =>
            dsimp only
            by_cases htm_le : t ≤ G.length
            · rw [min_eq_left htm_le]
              split_ifs with ht
              · exact ⟨rfl, ih_del, ih_live⟩
              · refine ⟨rfl, ?_, ?_⟩
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_del
                    | cons a as =>
                      cases a with
                      | zero => exact ih_del
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_del
                        | zero =>
                          cases as with
                          | nil => exact ih_del
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_del
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_del
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_del
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    have hlen := length_filter_ne_lt hfind
                                    omega
                                  · exact ih_del
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_live
                    | cons a as =>
                      cases a with
                      | zero => exact ih_live
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_live
                        | zero =>
                          cases as with
                          | nil => exact ih_live
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_live
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_live
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_live
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    exact (List.filter_sublist).trans ih_live
                                  · exact ih_live
            · have hmt : min t G.length = G.length := min_eq_right (by omega)
              rw [hmt]
              by_cases hm : G.length ≤ s.deletions
              · have hlive_nil : s.live = [] := by
                  apply List.eq_nil_of_length_eq_zero
                  omega
                simp only [hm, ↓reduceIte]
                by_cases ht : t ≤ s.deletions
                · simp [ht, ih_del, ih_live]
                · simp only [ht, ↓reduceIte]
                  cases S _ with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ⟨rfl, ih_del, ih_live⟩
                    | cons a as =>
                      cases a with
                      | zero => exact ⟨rfl, ih_del, ih_live⟩
                      | succ k =>
                        cases k with
                        | succ _ => exact ⟨rfl, ih_del, ih_live⟩
                        | zero =>
                          cases as with
                          | nil => exact ⟨rfl, ih_del, ih_live⟩
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ⟨rfl, ih_del, ih_live⟩
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ⟨rfl, ih_del, ih_live⟩
                              | nil =>
                                rw [hlive_nil] at ih_del ih_live
                                simp only [hlive_nil, List.find?_nil]
                                exact ⟨trivial, by simpa using ih_del, ih_live⟩
              · have ht : ¬ t ≤ s.deletions := by omega
                simp only [hm, ht, ↓reduceIte]
                refine ⟨trivial, ?_, ?_⟩
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_del
                    | cons a as =>
                      cases a with
                      | zero => exact ih_del
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_del
                        | zero =>
                          cases as with
                          | nil => exact ih_del
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_del
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_del
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_del
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    have hlen := length_filter_ne_lt hfind
                                    omega
                                  · exact ih_del
                · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                      s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
                  | mk fst snd =>
                    cases fst with
                    | nil => exact ih_live
                    | cons a as =>
                      cases a with
                      | zero => exact ih_live
                      | succ k =>
                        cases k with
                        | succ _ => exact ih_live
                        | zero =>
                          cases as with
                          | nil => exact ih_live
                          | cons id bs =>
                            cases bs with
                            | cons _ _ => exact ih_live
                            | nil =>
                              cases snd with
                              | cons _ _ => exact ih_live
                              | nil =>
                                simp only [Nat.zero_add]
                                cases hfind : s.live.find? (fun e => e.id = id) with
                                | none => exact ih_live
                                | some e =>
                                  dsimp only
                                  split_ifs with hu
                                  · dsimp only [contract]
                                    exact (List.filter_sublist).trans ih_live
                                  · exact ih_live

private lemma step_count_bound (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (hnot : (budgetRefreshRun K m n G η t false S ω i).stopped = false) :
    i + (budgetRefreshRun K m n G η t false S ω i).pending.length ≤
      G.length + (1 + G.length) * (budgetRefreshRun K m n G η t false S ω i).refreshes := by
  induction i with
  | zero =>
    simp [budgetRefreshRun]
  | succ i ih =>
    have hprev : (budgetRefreshRun K m n G η t false S ω i).stopped = false := by
      by_contra htrue
      have hst : (budgetRefreshRun K m n G η t false S ω i).stopped = true := by
        cases h : (budgetRefreshRun K m n G η t false S ω i).stopped <;> simp_all
      have hnext : (budgetRefreshRun K m n G η t false S ω (i + 1)).stopped = true := by
        dsimp only [budgetRefreshRun, budgetRefreshStep]
        simp [hst]
      rw [hnext] at hnot
      cases hnot
    have ih' := ih hprev
    have hlive := (refreshRun_eq_min_length K m n G η t S ω i).2.2
    dsimp only [budgetRefreshRun] at hnot ⊢
    set s := budgetRefreshRun K m n G η t false S ω i
    dsimp only [budgetRefreshStep] at hnot ⊢
    simp only [hprev, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
    revert hnot
    cases hpend : s.pending with
    | cons e es =>
      intro _
      rw [hpend] at ih'
      simp only [List.length_cons] at ih' ⊢
      omega
    | nil =>
      rw [hpend] at ih'
      simp only [List.length_nil, add_zero] at ih'
      dsimp only
      cases hcc : counterChoice (initialMaxDegree n G) false s with
      | some u =>
        intro _
        dsimp only [contract]
        have hlen : (incident s.live u.val).length ≤ G.length :=
          le_trans (List.length_filter_le _ _) hlive.length_le
        calc
          (i + 1) + (incident s.live u.val).length ≤ i + (1 + G.length) := by omega
          _ ≤ G.length + (1 + G.length) * s.refreshes + (1 + G.length) := by omega
          _ = G.length + (1 + G.length) * (s.refreshes + 1) := by ring
      | none =>
        dsimp only
        cases hdc : degreeChoice η (initialMaxDegree n G) s with
        | some u =>
          intro _
          dsimp only [contract]
          have hlen : (incident s.live u.val).length ≤ G.length :=
            le_trans (List.length_filter_le _ _) hlive.length_le
          calc
            (i + 1) + (incident s.live u.val).length ≤ i + (1 + G.length) := by omega
            _ ≤ G.length + (1 + G.length) * s.refreshes + (1 + G.length) := by omega
            _ = G.length + (1 + G.length) * (s.refreshes + 1) := by ring
        | none =>
          dsimp only
          split_ifs with hdel
          · intro hnot; simp at hnot
          · cases S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
            | mk fst snd =>
              cases fst with
              | nil => intro hnot; simp at hnot
              | cons a as =>
                cases a with
                | zero => intro hnot; simp at hnot
                | succ k =>
                  cases k with
                  | succ _ => intro hnot; simp at hnot
                  | zero =>
                    cases as with
                    | nil => intro hnot; simp at hnot
                    | cons id bs =>
                      cases bs with
                      | cons _ _ => intro hnot; simp at hnot
                      | nil =>
                        cases snd with
                        | cons _ _ => intro hnot; simp at hnot
                        | nil =>
                          simp only
                          cases s.live.find? (fun e => e.id = id) with
                          | none => intro hnot; simp at hnot
                          | some e =>
                            dsimp only
                            split_ifs with hu
                            · intro hnot
                              dsimp only [contract]
                              have hsub : (incident (s.live.filter (fun e => e.id ≠ id)) e.u).length ≤ G.length :=
                                le_trans (List.length_filter_le _ _)
                                  (le_trans (List.length_filter_le _ _) hlive.length_le)
                              calc
                                (i + 1) + (incident (s.live.filter (fun e => e.id ≠ id)) e.u).length
                                  ≤ i + (1 + G.length) := by omega
                                _ ≤ G.length + (1 + G.length) * s.refreshes + (1 + G.length) := by omega
                                _ = G.length + (1 + G.length) * (s.refreshes + 1) := by ring
                            · intro hnot; simp at hnot

theorem termination_of_prefix (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ)
    (hr : ∀ i, (budgetRefreshRun K m n G η t false S ω i).refreshes ≤
      2 * (budgetRefreshRun K m n G η t false S ω i).deletions + 3) :
    (budgetRefreshRun K m n G η t false S ω (8 * (G.length+1)^2)).stopped = true := by
  let i := 8 * (G.length+1)^2
  cases he : (budgetRefreshRun K m n G η t false S ω i).stopped with
  | true => rfl
  | false =>
    have hb := step_count_bound K m n G η t S ω i he
    have hd := (refreshRun_eq_min_length K m n G η t S ω i).2.1
    have hr' := hr i
    have hmul := Nat.mul_le_mul_left (1+G.length) (show
      (budgetRefreshRun K m n G η t false S ω i).refreshes ≤ 2*G.length+3 by omega)
    have hlt : G.length + (1+G.length)*(2*G.length+3) < i := by dsimp [i]; nlinarith
    omega


end BudgetAnalysis


open MeasureTheory ProbabilityTheory

namespace AdaptiveRefresh.Main

local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

/-- Tape entries in disjoint finite coordinate sets give independent random vectors. -/
theorem continuousTapeLaw_indepBlocks (A B : Finset ℕ) (hAB : Disjoint A B) :
    IndepFun (fun (ω : ℕ → ℝ) (i : A) => ω i)
      (fun (ω : ℕ → ℝ) (i : B) => ω i) continuousTapeLaw := by
  have h : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) continuousTapeLaw := by
    unfold continuousTapeLaw
    exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)
  exact iIndepFun.indepFun_finset A B hAB h (fun i => measurable_pi_apply i)

end AdaptiveRefresh.Main


open MeasureTheory ProbabilityTheory

namespace AdaptiveRefresh.Main

/-- All local tests imposed by a finite list of disjoint tape blocks have product probability. -/
theorem continuousTapeLaw_blockTests (test : (B : Finset ℕ) → Set (B → ℝ))
    (hMeas : ∀ B, MeasurableSet (test B))
    (blocks : List (Finset ℕ)) (hDisjoint : blocks.Pairwise Disjoint) :
    continuousTapeLaw {ω : ℕ → ℝ | ∀ B ∈ blocks, (fun i : B => ω i.val) ∈ test B} =
      (blocks.map fun (B : Finset ℕ) => continuousTapeLaw ((fun (ω : ℕ → ℝ) (i : B) => ω i.val) ⁻¹' test B)).prod := by
  classical
  induction blocks with
  | nil => simp
  | cons B blocks ih =>
    have hTail := (List.pairwise_cons.mp hDisjoint).2
    let rest : Finset ℕ := blocks.toFinset.biUnion id
    have hSub (A : Finset ℕ) (hA : A ∈ blocks) : A ⊆ rest := by
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨A, List.mem_toFinset.mpr hA, hi⟩
    have hSep : Disjoint B rest := by
      rw [Finset.disjoint_left]
      intro k hk hkr
      obtain ⟨A, hA, hki⟩ := Finset.mem_biUnion.mp hkr
      exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hDisjoint).1 A
        (List.mem_toFinset.mp hA)) hk hki
    let restrict (A : Finset ℕ) (hA : A ∈ blocks) (u : rest → ℝ) (i : A) : ℝ :=
      u ⟨i, hSub A hA i.property⟩
    let restTest : Set (rest → ℝ) := {u | ∀ (A : Finset ℕ) (hA : A ∈ blocks),
      restrict A hA u ∈ test A}
    have hf (A : Finset ℕ) (hA : A ∈ blocks) : Measurable (restrict A hA) := by
      refine measurable_pi_iff.mpr fun i => ?_
      exact measurable_pi_apply (⟨i, hSub A hA i.property⟩ : rest)
    have hRestMeas : MeasurableSet restTest := by
      have heq : restTest =
          ⋂ (A : Finset ℕ), ⋂ (hA : A ∈ blocks), restrict A hA ⁻¹' test A := by
        ext u
        simp [restTest]
      rw [heq]
      exact MeasurableSet.iInter fun A => MeasurableSet.iInter fun hA => hf A hA (hMeas A)
    have hRestEq : (fun (ω : ℕ → ℝ) (i : rest) => ω i.val) ⁻¹' restTest =
        {ω : ℕ → ℝ | ∀ A ∈ blocks, (fun i : A => ω i.val) ∈ test A} := rfl
    have hCons : {ω : ℕ → ℝ | ∀ A ∈ B :: blocks, (fun i : A => ω i.val) ∈ test A} =
        ((fun (ω : ℕ → ℝ) (i : B) => ω i.val) ⁻¹' test B) ∩
          ((fun (ω : ℕ → ℝ) (i : rest) => ω i.val) ⁻¹' restTest) := by
      rw [hRestEq]
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, List.mem_cons]
      constructor
      · intro h
        exact ⟨h B (Or.inl rfl), fun A hA => h A (Or.inr hA)⟩
      · rintro ⟨hB, hs⟩ A (rfl | hA)
        · exact hB
        · exact hs A hA
    rw [hCons, (continuousTapeLaw_indepBlocks B rest hSep).measure_inter_preimage_eq_mul
      _ _ (hMeas B) hRestMeas, hRestEq, ih hTail]
    rfl

end AdaptiveRefresh.Main




open MeasureTheory ProbabilityTheory

open AdaptiveRefresh.Main
namespace BudgetAnalysis

local instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

private theorem tapeThreshold_prob (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) :
    continuousTapeLaw.real {ω | ω i < p} = p := by
  have hMap : continuousTapeLaw.map (fun ω : ℕ → ℝ => ω i) =
      (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by
    unfold continuousTapeLaw
    exact Measure.infinitePi_map_eval _ i
  have hpre : {ω : ℕ → ℝ | ω i < p} = (fun ω : ℕ → ℝ => ω i) ⁻¹' Set.Iio p := rfl
  change (continuousTapeLaw {ω : ℕ → ℝ | ω i < p}).toReal = p
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Iio, hMap,
    Measure.restrict_apply measurableSet_Iio]
  have hInter : Set.Iio p ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨hx, hl, _⟩
      exact ⟨hl, hx⟩
    · rintro ⟨hl, hx⟩
      exact ⟨hx, hl, hx.trans_le hp1⟩
  rw [hInter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hp]

noncomputable def centeredTapeBit (p : ℝ) (i : ℕ) (ω : ℕ → ℝ) : ℝ :=
  if ω i < p then 1 - p else 0 - p

private theorem centeredTapeBit_measurable (p : ℝ) (i : ℕ) :
    Measurable (centeredTapeBit p i) :=
  Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

private theorem centeredTapeBit_indep (p : ℝ) :
    iIndepFun (centeredTapeBit p) continuousTapeLaw := by
  unfold continuousTapeLaw
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => if x < p then 1 - p else 0 - p)
    (fun _ => Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem centeredTapeBit_exp_split (p s : ℝ) (i : ℕ) :
    (fun ω => Real.exp (s * centeredTapeBit p i ω)) =
      (fun _ => Real.exp (s * (0 - p))) +
        Set.indicator {ω : ℕ → ℝ | ω i < p}
          (fun _ => Real.exp (s * (1 - p)) - Real.exp (s * (0 - p))) := by
  funext ω
  by_cases h : ω i < p <;> simp [centeredTapeBit, h]

private theorem centeredTapeBit_exp_integrable (p s : ℝ) (i : ℕ) :
    Integrable (fun ω => Real.exp (s * centeredTapeBit p i ω)) continuousTapeLaw := by
  rw [centeredTapeBit_exp_split]
  have hA : MeasurableSet {ω : ℕ → ℝ | ω i < p} :=
    measurableSet_lt (measurable_pi_apply i) measurable_const
  exact (integrable_const _).add ((integrable_const _).indicator hA)

private theorem centeredTapeBit_mgf (p s : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) :
    mgf (centeredTapeBit p i) continuousTapeLaw s =
      p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (0 - p)) := by
  have hA : MeasurableSet {ω : ℕ → ℝ | ω i < p} :=
    measurableSet_lt (measurable_pi_apply i) measurable_const
  rw [mgf, centeredTapeBit_exp_split]
  let c := Real.exp (s * (0 - p))
  let d := Real.exp (s * (1 - p)) - c
  change (∫ ω, c + ({u : ℕ → ℝ | u i < p}.indicator (fun _ => d)) ω ∂continuousTapeLaw) = _
  rw [integral_add (integrable_const c) ((integrable_const d).indicator hA),
    integral_const, integral_indicator_const _ hA, tapeThreshold_prob p hp hp1]
  dsimp only [c, d]
  simp only [probReal_univ, smul_eq_mul]
  ring

/-- Under the continuous tape law, any fixed block of incident-edge samples obeys the
two-sided degree-test bound at the sampling rate of Lemma 4.2. -/
theorem continuousTapeLaw_degreeTest (indices : Finset ℕ) (p η Δ : ℝ) (m : ℕ)
    (hm : 2 ≤ m) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hdegree : (indices.card : ℝ) ≤ Δ)
    (hrate : 10000 * Real.log (m : ℝ) ^ 2 ≤ η ^ 2 * p * Δ) :
    continuousTapeLaw {ω | η * p * Δ / 2 <
      |∑ i ∈ indices, centeredTapeBit p i ω|} ≤ ENNReal.ofReal ((m : ℝ)⁻¹ ^ 16) := by
  classical
  let X : (ℕ → ℝ) → ℝ := ∑ i ∈ indices, centeredTapeBit p i
  let a := η * p * Δ / 2
  let s := η / 4
  let bound := Real.exp (-625 * Real.log (m : ℝ) ^ 2)
  have hInd := centeredTapeBit_indep p
  have hX := centeredTapeBit_measurable p
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsAbs : |s| ≤ 1 := by rw [abs_of_nonneg hs]; dsimp [s]; linarith
  have hInt (v : ℝ) : Integrable (fun ω => Real.exp (v * X ω)) continuousTapeLaw :=
    hInd.integrable_exp_mul_sum hX (fun i _ => centeredTapeBit_exp_integrable p v i)
  have hMgf (v : ℝ) (hv : |v| ≤ 1) :
      mgf X continuousTapeLaw v ≤ Real.exp ((indices.card : ℝ) * (p * v ^ 2)) := by
    change mgf (∑ i ∈ indices, centeredTapeBit p i) continuousTapeLaw v ≤ _
    rw [hInd.mgf_sum hX indices]
    calc
      _ ≤ ∏ _i ∈ indices, Real.exp (p * v ^ 2) := by
        refine Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => ?_)
        rw [centeredTapeBit_mgf p v hp hp1]
        exact centeredBernoulli_expMoment_le p v hp hp1 hv
      _ = _ := by rw [Finset.prod_const, Real.exp_nat_mul]
  have hExponent : -s * a + (indices.card : ℝ) * (p * s ^ 2) ≤
      -625 * Real.log (m : ℝ) ^ 2 := by
    dsimp [s, a]
    apply (degreeTest_exponent p η Δ (indices.card : ℝ) hp hdegree).trans
    linarith only [hrate]
  have hUpper : continuousTapeLaw.real {ω | a ≤ X ω} ≤ bound := by
    refine (measure_ge_le_exp_mul_mgf a hs (hInt s)).trans ?_
    calc
      _ ≤ Real.exp (-s * a) * Real.exp ((indices.card : ℝ) * (p * s ^ 2)) :=
        mul_le_mul_of_nonneg_left (hMgf s hsAbs) (by positivity)
      _ = Real.exp (-s * a + (indices.card : ℝ) * (p * s ^ 2)) := by rw [Real.exp_add]
      _ ≤ bound := Real.exp_le_exp.mpr hExponent
  have hLower : continuousTapeLaw.real {ω | X ω ≤ -a} ≤ bound := by
    refine (measure_le_le_exp_mul_mgf (-a) (neg_nonpos.mpr hs) (hInt (-s))).trans ?_
    have hNeg := hMgf (-s) (by simpa only [abs_neg] using hsAbs)
    simp only [neg_neg, neg_sq] at hNeg ⊢
    refine (mul_le_mul_of_nonneg_left hNeg (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hExponent])
  have hSub : {ω | a < |X ω|} ⊆ {ω | a ≤ X ω} ∪ {ω | X ω ≤ -a} := by
    intro ω hω
    change a < |X ω| at hω
    rcases lt_abs.mp hω with h | h
    · exact Or.inl h.le
    · exact Or.inr (by simpa only [Set.mem_ofPred_eq, neg_neg] using neg_le_neg h.le)
  have hBad : continuousTapeLaw.real {ω | a < |X ω|} ≤ 2 * bound :=
    (measureReal_mono hSub).trans <| (measureReal_union_le _ _).trans (by linarith)
  have hBad' : continuousTapeLaw.real {ω | a < |X ω|} ≤ (m : ℝ)⁻¹ ^ 16 :=
    hBad.trans (degreeTest_exp_le_inv_pow m hm)
  simp only [X, Finset.sum_apply] at hBad'
  simpa [a, Measure.real] using ENNReal.ofReal_le_ofReal hBad'

end BudgetAnalysis



open scoped BigOperators
open MeasureTheory

open AdaptiveRefresh.Main
namespace BudgetAnalysis

noncomputable def degreeBlockTest (p η Δ : ℝ) (A : Finset ℕ) : Set (A → ℝ) :=
  {x | η * p * Δ / 2 < |∑ i : A, if x i < p then 1 - p else 0 - p|}

private theorem degreeBlockTest_measurable (p η Δ : ℝ) (A : Finset ℕ) :
    MeasurableSet (degreeBlockTest p η Δ A) := by
  change MeasurableSet {x : A → ℝ | η * p * Δ / 2 <
    |∑ i : A, if x i < p then 1 - p else 0 - p|}
  apply measurableSet_lt measurable_const
  apply continuous_abs.measurable.comp
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

private theorem degreeBlockTest_preimage (p η Δ : ℝ) (A : Finset ℕ) :
    ((fun (ω : ℕ → ℝ) (i : A) => ω i.val) ⁻¹' degreeBlockTest p η Δ A) =
      {ω : ℕ → ℝ | η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω|} := by
  ext ω
  simp only [degreeBlockTest, Set.mem_preimage, Set.mem_ofPred_eq, centeredTapeBit]
  have he : (∑ i : A, (fun j : ℕ => if ω j < p then 1 - p else 0 - p) i.val) =
      ∑ i ∈ A, if ω i < p then 1 - p else 0 - p :=
    Finset.sum_coe_sort A (fun j => if ω j < p then 1 - p else 0 - p)
  rw [he]

theorem degreeTests_event_measurable (p η Δ : ℝ) (blocks : List (Finset ℕ)) :
    MeasurableSet {ω : ℕ → ℝ | ∀ A ∈ blocks,
      η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω|} := by
  have hEq : {ω : ℕ → ℝ | ∀ A ∈ blocks,
      η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω|} =
      ⋂ (A : Finset ℕ), ⋂ (_ : A ∈ blocks),
        ((fun (ω : ℕ → ℝ) (i : A) => ω i.val) ⁻¹' degreeBlockTest p η Δ A) := by
    ext ω
    simp [degreeBlockTest_preimage]
  rw [hEq]
  exact MeasurableSet.iInter fun A => MeasurableSet.iInter fun _ =>
    (measurable_pi_iff.mpr fun (i : A) => measurable_pi_apply i.val)
      (degreeBlockTest_measurable p η Δ A)

/-- The probability that every test in a fixed transcript fails. -/
theorem continuousTapeLaw_degreeTests (blocks : List (Finset ℕ)) (p η Δ : ℝ) (m b : ℕ)
    (hm : 2 ≤ m) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hSize : ∀ A ∈ blocks, (A.card : ℝ) ≤ Δ)
    (hDisj : blocks.Pairwise Disjoint) (hNum : b ≤ blocks.length)
    (hRate : 10000 * Real.log (m : ℝ) ^ 2 ≤ η ^ 2 * p * Δ) :
    continuousTapeLaw {ω : ℕ → ℝ | ∀ A ∈ blocks,
      η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω|} ≤
      ENNReal.ofReal ((m : ℝ)⁻¹ ^ (16 * b)) := by
  let test := degreeBlockTest p η Δ
  let a : ENNReal := ENNReal.ofReal ((m : ℝ)⁻¹ ^ 16)
  have hEvent : {ω : ℕ → ℝ | ∀ A ∈ blocks,
      η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω|} =
      {ω : ℕ → ℝ | ∀ A ∈ blocks, (fun i : A => ω i.val) ∈ test A} := by
    ext ω
    simp only [Set.mem_ofPred_eq, test]
    exact forall₂_congr (fun A _ => by
      exact (Set.ext_iff.mp (degreeBlockTest_preimage p η Δ A) ω).symm)
  rw [hEvent, continuousTapeLaw_blockTests test (degreeBlockTest_measurable p η Δ) blocks hDisj]
  have hsingle (A : Finset ℕ) (hA : A ∈ blocks) : continuousTapeLaw
      ((fun (ω : ℕ → ℝ) (i : A) => ω i.val) ⁻¹' test A) ≤ a := by
    change continuousTapeLaw ((fun (ω : ℕ → ℝ) (i : A) => ω i.val) ⁻¹' degreeBlockTest p η Δ A) ≤ a
    rw [degreeBlockTest_preimage]
    exact continuousTapeLaw_degreeTest A p η Δ m hm hp hp1 hη hη1 (hSize A hA) hRate
  have hprod (xs : List (Finset ℕ))
      (hxs : ∀ A ∈ xs, A ∈ blocks) :
      (xs.map fun (A : Finset ℕ) => continuousTapeLaw
        ((fun (ω : ℕ → ℝ) (i : A) => ω i.val) ⁻¹' test A)).prod ≤ a ^ xs.length := by
    induction xs with
    | nil => simp
    | cons A xs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      gcongr
      · exact hsingle A (hxs A (by simp))
      · exact ih (fun B hB => hxs B (by simp [hB]))
  refine (hprod blocks (fun _ h => h)).trans ?_
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have ha : a ≤ 1 := by
    change ENNReal.ofReal _ ≤ 1
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hm1))
  calc
    _ ≤ a ^ b := pow_le_pow_of_le_one (show 0 ≤ a from bot_le) ha hNum
    _ = _ := by rw [show a = ENNReal.ofReal ((m : ℝ)⁻¹ ^ 16) from rfl,
        ← ENNReal.ofReal_pow (by positivity), ← pow_mul]

end BudgetAnalysis


open MeasureTheory AdaptiveRefresh.Main
namespace BudgetAnalysis

theorem capacity_log_le (M : ℕ) (hM : 2 ≤ M) :
    Real.log (M : ℝ) ≤ 1 + (M.log2 : ℝ) := by
  have hp : M < 2 ^ (M.log2 + 1) := Nat.lt_log2_self
  have hreal : (M : ℝ) ≤ (2 : ℝ) ^ (M.log2 + 1) := by exact_mod_cast hp.le
  have hl := Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hreal
  rw [Real.log_pow] at hl
  push_cast at hl
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hx := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (M.log2 : ℝ) + 1 by positivity)
  linarith

theorem budgetDegreeBlocks (m a K : ℕ) (ha : 1 ≤ a) (hK : a^2 ≤ K) (η Δ : ℝ)
    (hη : 0 < η) (hut : η ≤ 1/2) (hΔ : 0 < Δ)
    (hs : budgetSamplingRate K m η Δ < 1)
    (blocks : List (Finset ℕ)) (b : ℕ) (hb : b ≤ blocks.length)
    (hd : blocks.Pairwise Disjoint) (hsize : ∀ A ∈ blocks, (A.card : ℝ) ≤ Δ) :
    let p := budgetSamplingRate K m η Δ
    continuousTapeLaw {ω | ∀ A ∈ blocks,
      η * p * Δ / 2 < |∑ i ∈ A, centeredTapeBit p i ω|} ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)⁻¹ ^ (16*b*a)) := by
  let M := max 2 m
  have hM : 2 ≤ M := le_max_left _ _
  have hm' : 2 ≤ M^a := hM.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < M) ha)
  let p := budgetSamplingRate K m η Δ
  have hp0 : 0 ≤ p := le_min (by norm_num) (by positivity)
  have hrate : η ^ 2 * p * Δ = 10000 * (K : ℝ) * (1 + (M.log2 : ℝ)) ^ 2 := by
    have raw : 10^4 * (K : ℝ) * Δ⁻¹ * η⁻¹ ^ 2 * (1 + (M.log2 : ℝ))^2 < 1 := by
      simpa [budgetSamplingRate,M] using hs
    dsimp [p,budgetSamplingRate,M] at *
    rw [min_eq_right raw.le]
    field_simp [hη.ne',hΔ.ne'] <;> ring
  have hlog : Real.log (M : ℝ) ≤ 1+(M.log2 : ℝ) := capacity_log_le M hM
  have hlog0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have hrate' : 10000 * Real.log ((M^a : ℕ) : ℝ)^2 ≤ η^2*p*Δ := by
    rw [hrate, Nat.cast_pow, Real.log_pow, mul_pow]
    have hK' : (a : ℝ)^2 ≤ K := by exact_mod_cast hK
    calc
      _ ≤ 10000 * ((K : ℝ) * (1+(M.log2 : ℝ))^2) := by gcongr
      _ = _ := by ring
  have h := continuousTapeLaw_degreeTests blocks p η Δ (M^a) b hm' hp0 hs.le hη.le hut hsize hd hb hrate'
  simpa only [Nat.cast_pow, ← inv_pow, ← pow_mul, Nat.mul_comm a (16*b), M, p] using h

end BudgetAnalysis


open MeasureTheory AdaptiveRefresh.Main
namespace BudgetAnalysis

/-- Probability of any bad transcript at one deletion prefix. Only the finite
transcript family is supplied; the independent block bounds are proved. -/
theorem prefix_family_tail (m a K j : ℕ) (ha : 1 ≤ a) (hK : a^2 ≤ K) (η Δ : ℝ)
    (hη : 0 < η) (hut : η ≤ 1/2) (hΔ : 0 < Δ)
    (hs : budgetSamplingRate K m η Δ < 1)
    (family : Finset (List (Finset ℕ)))
    (hcard : family.card ≤ (max 2 m)^(2*(2*j+3)))
    (hblocks : ∀ bs ∈ family, 2*j+3-j-(2*j+3)/8 ≤ bs.length ∧
      bs.Pairwise Disjoint ∧ ∀ A ∈ bs, (A.card : ℝ) ≤ Δ) :
    let p := budgetSamplingRate K m η Δ
    continuousTapeLaw {ω | ∃ bs ∈ family, ∀ A ∈ bs,
      η*p*Δ/2 < |∑ i ∈ A, centeredTapeBit p i ω|} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)⁻¹ ^ a) := by
  classical
  let M := max 2 m
  let r := 2*j+3
  let b := r-j-r/8
  let p := budgetSamplingRate K m η Δ
  let E (bs : List (Finset ℕ)) := {ω | ∀ A ∈ bs, η*p*Δ/2 < |∑ i ∈ A, centeredTapeBit p i ω|}
  have hm : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by dsimp [M]; omega)
  have hmpos : (0:ℝ) < M := by linarith
  have hle : continuousTapeLaw (⋃ bs ∈ family, E bs) ≤
      ∑ _bs ∈ family, ENNReal.ofReal ((M : ℝ)⁻¹ ^ (16*b*a)) := by
    apply (measure_biUnion_finset_le _ _).trans
    apply Finset.sum_le_sum
    intro bs hx
    obtain ⟨hn, hd, hz⟩ := hblocks bs hx
    exact budgetDegreeBlocks m a K ha hK η Δ hη hut hΔ hs bs b hn hd hz
  have hset : {ω | ∃ bs ∈ family, ω ∈ E bs} = ⋃ bs ∈ family, E bs := by ext; simp
  change continuousTapeLaw {ω | ∃ bs ∈ family, ω ∈ E bs} ≤ _
  rw [hset]
  refine hle.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hc : (family.card : ℝ) ≤ (M : ℝ)^(2*r) := by exact_mod_cast hcard
  have hlin : 2*r+1 ≤ 16*b := by dsimp [b,r]; omega
  have hexp : 2*r+a ≤ 16*b*a := by
    calc
      _ ≤ (2*r)*a+a := by have := Nat.mul_le_mul_left (2*r) ha; omega
      _ = (2*r+1)*a := by ring
      _ ≤ _ := Nat.mul_le_mul_right a hlin
  calc
    _ ≤ (M : ℝ)^(2*r) * (M : ℝ)⁻¹^(16*b*a) := by gcongr
    _ ≤ (M : ℝ)^(2*r) * (M : ℝ)⁻¹^(2*r+a) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hm) hexp
    _ = _ := by rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hmpos.ne', one_pow, one_mul]

end BudgetAnalysis


open MeasureTheory AdaptiveRefresh.Main
namespace BudgetAnalysis

theorem all_prefix_budget (m d : ℕ) (c : ℝ) (h : c ≤ (d : ℝ)) :
    (m+1 : ℕ) * (((max 2 m : ℕ) : ℝ)⁻¹)^(d+4) ≤ budgetFailureHalf m c / 2 := by
  let M : ℝ := ((max 2 m : ℕ) : ℝ)
  have h2 : 2 ≤ M := by dsimp only [M]; exact_mod_cast (le_max_left 2 m)
  have hpos : 0 < M := by linarith
  have hm : (m:ℝ) ≤ M := by dsimp only [M]; exact_mod_cast (le_max_right 2 m)
  have hd : M⁻¹^d ≤ M ^ (-c : ℝ) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hpos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg h)
  have h4 : (m+1 : ℝ) * M⁻¹ ^ 4 ≤ 1/4 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hcube : (2:ℝ)^3 ≤ M^3 := by gcongr
    have hpow := mul_le_mul_of_nonneg_right hcube hpos.le
    nlinarith
  unfold budgetFailureHalf
  rw [Nat.cast_add, Nat.cast_one]
  change ((m:ℝ)+1) * M⁻¹^(d+4) ≤ M ^ (-c : ℝ) / 2 / 2
  rw [pow_add]
  calc
    _ = M⁻¹^d * (((m:ℝ)+1) * M⁻¹^4) := by ring
    _ ≤ M ^ (-c : ℝ) * (1/4) := mul_le_mul hd h4 (by positivity) (by positivity)
    _ = _ := by ring

end BudgetAnalysis


open BudgetAnalysis AdaptiveRefresh.Main MeasureTheory

theorem solution (c : ℝ) (K : ℕ) (hK : (⌈c⌉₊ + 4)^2 ≤ K)
    (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (hη : 0 < η) (hu : η < 1/2) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) :
    continuousTapeLaw (budgetReferenceGood K n m T η G S (fun _ _ => True))ᶜ ≤
      ENNReal.ofReal (budgetFailureHalf m c / 2) := by
  classical
  let d := ⌈c⌉₊
  let a := d + 4
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hK1 : 1 ≤ K := (show 1 ≤ a^2 by nlinarith).trans hK
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  let run := budgetRefreshRun K m n G η T false S
  let Q := fun (_ _ : Graph) => True
  change continuousTapeLaw (budgetReferenceGood K n m T η G S Q)ᶜ ≤ _
  by_cases hex : G.isEmpty = true ∨ p = 1
  · have he : budgetReferenceGood K n m T η G S Q = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      exact hex.elim Or.inl (fun hp => Or.inr (Or.inl hp))
    simp [he]
  have hn : G ≠ [] := fun he => hex (Or.inl (by simp [he]))
  have hd : 0 < Δ := maxDegree_pos n G hg hw hn
  have hp : p < 1 := lt_of_le_of_ne (min_le_left _ _) (fun he => hex (Or.inr he))
  let N := 8*(G.length+1)^2
  let badR (j : ℕ) := {ω | ∃ i, (run ω i).deletions = j ∧ 2*j+3 < (run ω i).refreshes}
  let allR := ⋃ j ∈ Finset.range (m+1), badR j
  have hR (j : ℕ) (hj : j ∈ Finset.range (m+1)) :
      continuousTapeLaw (badR j) ≤ ENNReal.ofReal (((max 2 m : ℕ) : ℝ)⁻¹^a) := by
    obtain ⟨family,hcard,hblocks,hcover⟩ := budget_prefix_transcript_cover K n m T η G S
      hK1 hη hu hg hm hw hn hp j (by simpa using Finset.mem_range.mp hj)
    apply le_trans (measure_mono ?_) (prefix_family_tail m a K j ha hK
      η Δ hη hu.le hd hp family hcard hblocks)
    intro ω hω
    exact hcover ω hω
  have hprobR : continuousTapeLaw allR ≤ ENNReal.ofReal (budgetFailureHalf m c/2) := by
    apply (measure_biUnion_finset_le _ _).trans
    apply (Finset.sum_le_sum hR).trans
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (all_prefix_budget m d c (Nat.le_ceil _))
  apply le_trans (measure_mono ?_) hprobR
  intro ω hbad
  by_contra haway
  have hr i : (run ω i).refreshes ≤ 2*(run ω i).deletions+3 := by
    by_contra! ht
    have hd' := (BudgetAnalysis.refreshRun_eq_min_length K m n G η T S ω i).2.1
    have hj : (run ω i).deletions < m+1 := by dsimp only [run]; omega
    exact haway (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr
      ⟨Finset.mem_range.mpr hj, ⟨i,rfl,ht⟩⟩⟩)
  have hstop := termination_of_prefix K m n G η T S ω hr
  exact hbad (Or.inr (Or.inr ⟨hstop,fun i => ⟨hr i,fun _ => trivial⟩⟩))
