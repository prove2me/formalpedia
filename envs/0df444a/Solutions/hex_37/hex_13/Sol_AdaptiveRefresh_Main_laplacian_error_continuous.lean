-- Prove2me | solution 1 for AdaptiveRefresh.Main.laplacian_error_continuous
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-09T23:17:18.465773+00:00
-- url     : https://prove2.me/submissions/d01c0674-021e-43da-bcaa-4eced01cefd3

import Mathlib
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess
import Theorems.hex_ac.hex_48.Thm_AdaptiveRefresh_Main_adjacency_and_termination_continuous

namespace AdaptiveRefresh.Main

def decodeDeleteCommand (cmd : List ℕ) : Option ℕ :=
  match cmd with
  | [1, id] => some id
  | _ => none

def decodeDeleteResponse (out : EncodedUpdate) : Option ℕ :=
  if out.2.length = 0 then decodeDeleteCommand out.1 else none

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

/-- Deterministic work chosen before reading the next tape entry. -/
inductive CounterControl (n : ℕ) where
  | idle
  | stop
  | sample (edge : Edge) (rest : Graph)
  | refresh (vertex : Fin n) (isCounter : Bool) (deletion : Option ℕ)

noncomputable def counterControl {n : ℕ} (Δ η : ℝ) (t : ℕ)
    (s : RefreshState n) (command : Option ℕ) : CounterControl n :=
  if s.stopped then .idle else
    match s.pending with
    | e :: es => .sample e es
    | [] =>
      match counterChoice Δ false s with
      | some u => .refresh u true none
      | none =>
        match degreeChoice η Δ s with
        | some u => .refresh u false none
        | none =>
          if t ≤ s.deletions then .stop else
            match command with
            | none => .stop
            | some id =>
              match s.live.find? (fun e => e.id = id) with
              | none => .stop
              | some e => if hu : e.u < n then .refresh ⟨e.u, hu⟩ false (some id) else .stop

def counterStrategyInput {n : ℕ} (s : RefreshState n) : History :=
  (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
    s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2)

def counterWithDeletion {n : ℕ} (s : RefreshState n) (id : ℕ) : RefreshState n :=
  let hist := counterStrategyInput s
  {s with
    live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1,
    history := (hist.1 ++ [1, id], hist.2.1, hist.2.2)}

noncomputable def applyCounterControl {n : ℕ} (p x : ℝ) (s : RefreshState n) :
    CounterControl n → RefreshState n
  | .idle => s
  | .stop => {s with stopped := true}
  | .sample e es =>
    let H := if x < p then s.H ++ [{e with weight := p⁻¹}] else s.H
    {s with
      transient := s.transient ++ [e], H := H, pending := es,
      variance := fun v => s.variance v + if v.val = e.u ∨ v.val = e.v then p⁻¹ else 0,
      history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])}
  | .refresh u isCounter none => contract u isCounter false x s
  | .refresh u isCounter (some id) => contract u isCounter false x (counterWithDeletion s id)

theorem refreshStep_applyCounterControl (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n) :
    refreshStep n G η t false S ω i s =
      applyCounterControl (samplingRate η (initialMaxDegree n G) G.length) (ω i) s
        (counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))) := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | cons e es => simp [refreshStep, counterControl, applyCounterControl, hst, hpend]
    | nil =>
      simp only [refreshStep, counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend,
        counterStrategyInput]
      cases hctr : counterChoice (initialMaxDegree n G) false s with
      | some u => simp [applyCounterControl, hpend]
      | none =>
        cases hdeg : degreeChoice η (initialMaxDegree n G) s with
        | some u => simp [applyCounterControl, hpend]
        | none =>
          by_cases ht : t ≤ s.deletions
          · simp [ht, applyCounterControl, hpend]
          · simp only [ht, ↓reduceIte]
            generalize S
              (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) = response
            rcases response with ⟨cmd, values⟩
            rcases values with _ | ⟨_, _⟩
            · rcases cmd with _ | ⟨tag, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases tag with _ | tag
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨id, rest⟩
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              rcases rest with _ | ⟨_, _⟩
              swap
              · simp [decodeDeleteResponse, decodeDeleteCommand, applyCounterControl, hpend]
              simp only [Nat.zero_add, decodeDeleteResponse, List.length_nil, ↓reduceIte, decodeDeleteCommand]
              cases hfind : s.live.find? (fun e => e.id = id) with
              | none => simp [applyCounterControl, hpend]
              | some e =>
                by_cases hu : e.u < n <;>
                  simp [hu, applyCounterControl, counterWithDeletion, counterStrategyInput, hpend, hst]
            · cases cmd <;> simp [decodeDeleteResponse, applyCounterControl, hpend]
  · simp [refreshStep, counterControl, applyCounterControl, hst]

end AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main

noncomputable def counterRunControl {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (i : ℕ) (ω : ℕ → ℝ) : CounterControl n :=
  let s := refreshRun n G η t false S ω i
  counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))

theorem counterControl_pending {n : ℕ} (Δ η : ℝ) (t : ℕ) (s : RefreshState n)
    (cmd : Option ℕ) :
    match counterControl Δ η t s cmd with
    | .sample e es => s.pending = e :: es
    | .refresh _ _ _ => s.pending = []
    | _ => True := by
  by_cases hst : s.stopped = true
  · simp [counterControl, hst]
  · cases hpend : s.pending with
    | cons e es => simp [counterControl, hst, hpend]
    | nil =>
      simp only [counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend]
      cases counterChoice Δ false s with
      | some u => trivial
      | none =>
        dsimp only
        cases degreeChoice η Δ s with
        | some u => trivial
        | none =>
          dsimp only
          by_cases ht : t ≤ s.deletions
          · simp [ht]
          · simp only [ht, ↓reduceIte]
            cases cmd with
            | none => trivial
            | some d =>
              dsimp only
              cases s.live.find? (fun e => e.id = d) with
              | none => trivial
              | some e => by_cases hu : e.u < n <;> simp [hu]

private theorem filter_partition_perm {α : Type*} (p : α → Bool) (l : List α) :
    ((l.filter (fun e => !p e)) ++ l.filter p).Perm l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    cases h : p e
    · simpa [h] using ih.cons e
    · simpa only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, if_false, if_true]
        using (List.perm_middle : (l.filter (fun e => !p e) ++ e :: l.filter p).Perm
          (e :: (l.filter (fun e => !p e) ++ l.filter p))).trans (ih.cons e)

theorem incident_partition_perm (L : Graph) (u : ℕ) :
    (removeIncident L u ++ incident L u).Perm L := by
  have he : (fun e : Edge => decide (e.u ≠ u ∧ e.v ≠ u)) =
      (fun e => !decide (e.u = u ∨ e.v = u)) := by
    funext e
    by_cases hu : e.u = u <;> by_cases hv : e.v = u <;> simp [hu, hv]
  unfold incident removeIncident
  rw [he]
  exact filter_partition_perm _ _

theorem refreshRun_partition_perm {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := refreshRun n G η t false S ω i
    (s.transient ++ s.pending).Perm s.live := by
  induction i with
  | zero => simp [refreshRun]
  | succ i ih =>
    dsimp only at ih ⊢
    let s := refreshRun n G η t false S ω i
    let p := samplingRate η (initialMaxDegree n G) G.length
    let a := counterRunControl (n := n) G η t S i ω
    have hc : refreshRun n G η t false S ω (i + 1) = applyCounterControl p (ω i) s a :=
      refreshStep_applyCounterControl n G η t S ω i s
    have hp := counterControl_pending (initialMaxDegree n G) η t s
      (decodeDeleteResponse (S (counterStrategyInput s)))
    change (match (generalizing := false) a with
      | .sample e es => s.pending = e :: es
      | .refresh _ _ _ => s.pending = []
      | _ => True) at hp
    rw [hc]
    cases ha : a with
    | idle | stop => exact ih
    | sample e es =>
      change (s.transient ++ s.pending).Perm s.live at ih
      rw [ha] at hp
      have he : s.pending = e :: es := hp
      rw [he] at ih
      simpa [applyCounterControl, List.append_assoc] using ih
    | refresh u flag id =>
      cases id <;> exact incident_partition_perm _ _

theorem adjacency_perm (n : ℕ) {G H : Graph} (h : G.Perm H) :
    adjacency n G = adjacency n H := by
  ext a b
  change (G.map _).sum = (H.map _).sum
  exact (h.map _).sum_eq

end AdaptiveRefresh.Main

open MeasureTheory

namespace AdaptiveRefresh.Main

noncomputable def adjacencyErrorBound (n : ℕ) (G : Graph) (η : ℝ) : ℝ :=
  η * initialMaxDegree n G / 2

def refreshStepHorizon (G : Graph) : ℕ := 8 * G.length ^ 2

def adjacencyAndTerminationGood (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy) :
    Set (ℕ → ℝ) :=
  {ω | (refreshRun n G η t false S ω (refreshStepHorizon G)).stopped = true ∧
    ∀ i, opNorm (adjacencyError (refreshRun n G η t false S ω i)) ≤ adjacencyErrorBound n G η}

end AdaptiveRefresh.Main

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace AdaptiveRefresh.Main

theorem completed_degree_error {n : ℕ} (s : RefreshState n) (η Δ : ℝ)
    (hs : Completed η Δ false s) (v : Fin n) :
    |degree n s.H v - degree n s.live v| ≤ η * Δ / 2 := by
  classical
  by_contra! hv
  have hf : ((List.finRange n).filter
      (fun u => η * Δ / 2 < |degree n s.H u - degree n s.live u|)) = [] := by
    exact List.head?_eq_none_iff.mp hs.2.2
  have hmem : v ∈ (List.finRange n).filter
      (fun u => η * Δ / 2 < |degree n s.H u - degree n s.live u|) :=
    List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
  simp [hf] at hmem

theorem completed_laplacian_of_adjacency {n : ℕ} (s : RefreshState n) (η Δ : ℝ)
    (hbound : 0 ≤ η * Δ / 2) (hs : Completed η Δ false s)
    (htransient : adjacency n s.transient = adjacency n s.live)
    (hadj : opNorm (adjacencyError s) ≤ η * Δ / 2) :
    opNorm (laplacian n s.H - laplacian n s.live) ≤ η * Δ := by
  let A := Matrix.diagonal (fun v => degree n s.H v - degree n s.live v)
  have hA : ‖A‖ ≤ η * Δ / 2 := by
    dsimp [A]
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hbound).mpr fun v => by
      rw [Real.norm_eq_abs]
      exact completed_degree_error s η Δ hs v
  have he : laplacian n s.H - laplacian n s.live = A - adjacencyError s := by
    unfold adjacencyError
    rw [htransient]
    ext u v
    simp only [laplacian, SpectralSparsify.Sampling.lapMat, Matrix.sub_apply,
      SpectralSparsify.Sampling.degMat, A, degree, adjacency]
    by_cases huv : u = v <;> simp [Matrix.diagonal_apply, huv] <;> ring
  rw [he]
  change ‖A - adjacencyError s‖ ≤ η * Δ
  calc
    _ ≤ ‖A‖ + ‖adjacencyError s‖ := norm_sub_le _ _
    _ ≤ η * Δ / 2 + η * Δ / 2 := add_le_add hA hadj
    _ = _ := by ring

theorem laplacian_error_reduction (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy)
    (hjoint : ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤
      continuousTapeLaw (adjacencyAndTerminationGood n G η t S))
    (hcompleted : ∀ ω i, let s := refreshRun n G η t false S ω i
      Completed η (initialMaxDegree n G) false s →
        adjacency n s.transient = adjacency n s.live) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤ continuousTapeLaw {ω |
      (refreshRun n G η t false S ω (8 * G.length ^ 2)).stopped = true ∧
      ∀ i : ℕ, Completed η (initialMaxDegree n G) false (refreshRun n G η t false S ω i) →
        opNorm (laplacian n (refreshRun n G η t false S ω i).H -
          laplacian n (refreshRun n G η t false S ω i).live) ≤ η * initialMaxDegree n G} := by
  refine hjoint.trans (measure_mono ?_)
  intro ω hω
  refine ⟨hω.1, fun i hi => completed_laplacian_of_adjacency _ _ _ ?_ hi (hcompleted ω i hi) (hω.2 i)⟩
  exact div_nonneg (mul_nonneg hctx.2.2.2.2.1.le hctx.2.2.2.2.2.2.1.le) (by norm_num)

end AdaptiveRefresh.Main

open MeasureTheory

namespace AdaptiveRefresh.Main

theorem completed_adjacency_live (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (hs : Completed η (initialMaxDegree n G) false (refreshRun n G η t false S ω i)) :
    let s := refreshRun n G η t false S ω i
    adjacency n s.transient = adjacency n s.live := by
  have h := refreshRun_partition_perm (n := n) G η t S ω i
  dsimp only at h
  rw [hs.1, List.append_nil] at h
  exact adjacency_perm n h

theorem laplacian_from_joint_event (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy)
    (hjoint : ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤
      continuousTapeLaw (adjacencyAndTerminationGood n G η t S)) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤ continuousTapeLaw {ω |
      (refreshRun n G η t false S ω (8 * G.length ^ 2)).stopped = true ∧
      ∀ i : ℕ, Completed η (initialMaxDegree n G) false (refreshRun n G η t false S ω i) →
        opNorm (laplacian n (refreshRun n G η t false S ω i).H -
          laplacian n (refreshRun n G η t false S ω i).live) ≤ η * initialMaxDegree n G} :=
  laplacian_error_reduction n G η t hctx S hjoint (completed_adjacency_live n G η t S)

end AdaptiveRefresh.Main

open MeasureTheory AdaptiveRefresh.Main

theorem solution (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (hS : Measurable S) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤ continuousTapeLaw {ω |
      (refreshRun n G η t false S ω (8 * G.length ^ 2)).stopped = true ∧
      ∀ i : ℕ, Completed η (initialMaxDegree n G) false (refreshRun n G η t false S ω i) →
        opNorm (laplacian n (refreshRun n G η t false S ω i).H - laplacian n (refreshRun n G η t false S ω i).live) ≤
          η * initialMaxDegree n G} :=
  laplacian_from_joint_event n G η t hctx S
    (adjacency_and_termination_continuous n G η t hctx S hS)
