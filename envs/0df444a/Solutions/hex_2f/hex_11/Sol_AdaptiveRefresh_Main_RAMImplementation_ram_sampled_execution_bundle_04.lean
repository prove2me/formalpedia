-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_04
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T23:42:06.52572+00:00
-- url     : https://prove2.me/submissions/383db51d-be30-4f66-b54e-ddf3d3ca4ac5

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

import Theorems.hex_c4.hex_84.Thm_AdaptiveRefresh_Main_RAMImplementation_forestLeafTablesCode_correct

import Theorems.hex_fb.hex_12.Thm_AdaptiveRefresh_Main_RAMImplementation_halves_after_refresh_length

import Theorems.hex_5c.hex_86.Thm_AdaptiveRefresh_Main_RAMImplementation_packed_sampled_degree

import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate

import Theorems.hex_81.hex_08.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_arithmetic

import Theorems.hex_fe.hex_cc.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_03

import Theorems.hex_59.hex_6d.Thm_AdaptiveRefresh_Main_budget_sampling_work_bound

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetReplay
end AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetAnalysis
end AdaptiveRefresh.Main.RAMImplementation.BudgetAnalysis

private theorem AdaptiveRefresh.Main.RAMImplementation.buildForestEntry_correct : type_of% (@And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03)) := @And.left _ _ (AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03)

local notation "log2Kernel_correct" => (And.left AdaptiveRefresh.Main.RAMImplementation.ram_rate_arithmetic)

section

open scoped Matrix.Norms.L2Operator

open MeasureTheory AdaptiveRefresh.Main

set_option autoImplicit false

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetAnalysis

private def decodeDeleteCommand (cmd : List ℕ) : Option ℕ :=
  match cmd with
  | [1, id] => some id
  | _ => none

private def decodeDeleteResponse (out : EncodedUpdate) : Option ℕ :=
  if out.2.length = 0 then decodeDeleteCommand out.1 else none

end AdaptiveRefresh.Main.RAMImplementation.BudgetAnalysis

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetAnalysis

/-- Deterministic work chosen before reading the next tape entry. -/
private inductive CounterControl (n : ℕ) where
  | idle
  | stop
  | sample (edge : Edge) (rest : Graph)
  | refresh (vertex : Fin n) (isCounter : Bool) (deletion : Option ℕ)

private noncomputable def counterControl {n : ℕ} (Δ η : ℝ) (t : ℕ)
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

private def counterStrategyInput {n : ℕ} (s : RefreshState n) : History :=
  (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
    s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2)

private def counterWithDeletion {n : ℕ} (s : RefreshState n) (id : ℕ) : RefreshState n :=
  let hist := counterStrategyInput s
  {s with
    live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1,
    history := (hist.1 ++ [1, id], hist.2.1, hist.2.2)}

private noncomputable def applyCounterControl {n : ℕ} (p x : ℝ) (s : RefreshState n) :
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

private theorem refreshStep_applyCounterControl (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n) :
    budgetRefreshStep K m n G η t false S ω i s =
      applyCounterControl (budgetSamplingRate K m η (initialMaxDegree n G)) (ω i) s
        (counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))) := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | cons e es => simp [budgetRefreshStep, counterControl, applyCounterControl, hst, hpend]
    | nil =>
      simp only [budgetRefreshStep, counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend,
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
  · simp [budgetRefreshStep, counterControl, applyCounterControl, hst]

end AdaptiveRefresh.Main.RAMImplementation.BudgetAnalysis

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetAnalysis

private noncomputable def counterRunControl (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (i : ℕ) (ω : ℕ → ℝ) : CounterControl n :=
  let s := budgetRefreshRun K m n G η t false S ω i
  counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))

private theorem counterControl_pending {n : ℕ} (Δ η : ℝ) (t : ℕ) (s : RefreshState n)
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

private theorem incident_partition_perm (L : Graph) (u : ℕ) :
    (removeIncident L u ++ incident L u).Perm L := by
  have he : (fun e : Edge => decide (e.u ≠ u ∧ e.v ≠ u)) =
      (fun e => !decide (e.u = u ∨ e.v = u)) := by
    funext e
    by_cases hu : e.u = u <;> by_cases hv : e.v = u <;> simp [hu, hv]
  unfold incident removeIncident
  rw [he]
  exact filter_partition_perm _ _

private theorem refreshRun_partition_perm (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := budgetRefreshRun K m n G η t false S ω i
    (s.transient ++ s.pending).Perm s.live := by
  induction i with
  | zero => simp [budgetRefreshRun]
  | succ i ih =>
    dsimp only at ih ⊢
    let s := budgetRefreshRun K m n G η t false S ω i
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let a := counterRunControl K m (n := n) G η t S i ω
    have hc : budgetRefreshRun K m n G η t false S ω (i + 1) = applyCounterControl p (ω i) s a :=
      refreshStep_applyCounterControl K m n G η t S ω i s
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

end AdaptiveRefresh.Main.RAMImplementation.BudgetAnalysis

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetAnalysis

private theorem completed_degree_error {n : ℕ} (s : RefreshState n) (η Δ : ℝ)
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

end AdaptiveRefresh.Main.RAMImplementation.BudgetAnalysis

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem pairWeights_sum_eq_incident_weight (n : ℕ) (L : Graph)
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

private theorem degree_eq_incident_weight (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) (u : Fin n) :
    degree n L u = ((incident L u.val).map Edge.weight).sum := by
  exact pairWeights_sum_eq_incident_weight n L hL u

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

/-- The operation at a contraction, recorded without its random draws. A deletion
carries its original edge index, so the alphabet is finite even for arbitrary identities. -/
private abbrev RefreshTranscriptOp (n m : ℕ) := Fin m ⊕ (Fin n × Bool)

/-- All pending samples have been executed at a transcript boundary. Each live
edge is tagged with the tape position of its last sample. -/
private structure RefreshReplay where
  live : Graph
  tags : List (Edge × ℕ)
  next : ℕ

private def RefreshReplay.vertex {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length) : ℕ :=
  match op with
  | .inl k => G[k].u
  | .inr (v, _) => v

private def RefreshReplay.isDegree {n m : ℕ} : RefreshTranscriptOp n m → Bool
  | .inl _ => false
  | .inr (_, counter) => !counter

private def RefreshReplay.afterDeletion {n : ℕ} (G : Graph) (op : RefreshTranscriptOp n G.length)
    (s : RefreshReplay) : Graph :=
  match op with
  | .inl k => s.live.filter (fun e => e.id ≠ G[k].id)
  | .inr _ => s.live

open RefreshReplay

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

/-- A summary tree that breaks ties toward the smaller vertex has the
same answer as the ordered reference scan. -/
private theorem firstVertex_of_minimal {n : ℕ} (p : Fin n → Bool) (u : Fin n)
    (hu : p u = true) (hmin : ∀ v, p v = true → u ≤ v) :
    ((List.finRange n).filter p).head? = some u := by
  let xs := (List.finRange n).filter p
  have hm : u ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange _,hu⟩
  have hp : xs.Pairwise (· ≤ ·) := (List.pairwise_le_finRange n).filter _
  cases he : xs with
  | nil => rw [he] at hm; cases hm
  | cons v vs =>
    have hv : v ∈ xs := he ▸ List.mem_cons_self
    have huv := hmin _ (List.mem_filter.mp hv).2
    rw [he] at hp hm
    have hvu : v ≤ u := by
      rcases List.mem_cons.mp hm with rfl | ht
      · exact le_rfl
      · exact (List.pairwise_cons.mp hp).1 _ ht
    change xs.head? = some u
    rw [he,le_antisymm hvu huv]; rfl

/-- Read the maximum counter and its least maximizing vertex, and compare
the value with the reference's inclusive counter threshold. -/
private theorem counterChoice_of_summary {n : ℕ} (s : RefreshState n) (Δ : ℝ) (u : Fin n)
    (hm : ∀ v, s.estimated v ≤ s.estimated u)
    (hf : ∀ v, s.estimated v = s.estimated u → u ≤ v) :
    counterChoice Δ false s = if 8*Δ ≤ s.estimated u then some u else none := by
  classical
  simp only [counterChoice,Bool.false_eq_true,if_false]
  split
  next h =>
    apply firstVertex_of_minimal
    · simpa using And.intro h hm
    · intro v hv
      have hv' : 8*Δ ≤ s.estimated v ∧ ∀ j, s.estimated j ≤ s.estimated v := of_decide_eq_true hv
      exact hf _ (le_antisymm (hm _) (hv'.2 _))
  next h =>
    have hfilt (v : Fin n) : ¬ (8*Δ ≤ s.estimated v ∧ ∀ j, s.estimated j ≤ s.estimated v) :=
      fun hv => h (hv.1.trans (hm v))
    simp [hfilt]

private theorem degreeChoice_of_summary {n : ℕ} (s : RefreshState n) (η Δ : ℝ) (u : Fin n)
    (hm : ∀ v, degreeViolationScore s η Δ v ≤ degreeViolationScore s η Δ u)
    (hf : ∀ v, degreeViolationScore s η Δ v = degreeViolationScore s η Δ u → u ≤ v) :
    degreeChoice η Δ s = if degreeViolationScore s η Δ u = 1 then some u else none := by
  classical
  unfold degreeChoice
  by_cases h : η*Δ/2 < |degree n s.H u - degree n s.live u|
  · rw [if_pos (by simp [degreeViolationScore,h])]
    apply firstVertex_of_minimal
    · exact decide_eq_true h
    · intro v hv
      exact hf v (by simp [degreeViolationScore,of_decide_eq_true hv,h])
  · rw [if_neg (by simp [degreeViolationScore,h])]
    have hn (v : Fin n) : ¬ η*Δ/2 < |degree n s.H v - degree n s.live v| := by
      intro hv
      have := hm v
      norm_num [degreeViolationScore,h,hv] at this
    simp [hn]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

end AdaptiveRefresh.Main.RAMImplementation

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

end AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.RAMImplementation

private def counterWithDeletion {n : ℕ} (s : RefreshState n) (id : ℕ) : RefreshState n :=
  let hist := counterStrategyInput s
  {s with
    live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1,
    history := (hist.1 ++ [1, id], hist.2.1, hist.2.2)}

private noncomputable def applyCounterControl {n : ℕ} (p x : ℝ) (s : RefreshState n) :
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

end AdaptiveRefresh.Main.RAMImplementation

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

end AdaptiveRefresh.Main.RAMImplementation

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

end AdaptiveRefresh.Main.RAMImplementation

end

section

open scoped BigOperators

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem incident_weight_of_unweighted (G : Graph) (hw : ∀ e ∈ G, e.weight = 1) :
    (G.map Edge.weight).sum = (G.length : ℝ) := by
  induction G with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [hw e (by simp), ih (fun f hf => hw f (by simp [hf])), add_comm]

private theorem degree_of_live_supported_le_initial (n : ℕ) (G H : Graph) (v : Fin n)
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

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem repairChoiceCode_correct {n : ℕ} (z : RefreshState n) (η Δ : ℝ) (s : ArithmeticState)
    (u v : Fin n) (cu : ∀ j, z.estimated j ≤ z.estimated u)
    (ct : ∀ j, z.estimated j = z.estimated u → u ≤ j)
    (dv : ∀ j, degreeViolationScore z η Δ j ≤ degreeViolationScore z η Δ v)
    (dt : ∀ j, degreeViolationScore z η Δ j = degreeViolationScore z η Δ v → v ≤ j)
    (hp : s.pc = 0) (hh : s.halted = false) (hθ : s.rr 140 = 8*Δ)
    (hc : s.rm (s.nr 140) = z.estimated u) (hci : s.nm (s.nr 140) = u.val)
    (hd : s.rm (s.nr 141) = degreeViolationScore z η Δ v) (hdi : s.nm (s.nr 141) = v.val) :
    ∃ k ≤ 7, let a := (arithmeticStep repairChoiceCode)^[k] s
      a.halted = false ∧ a.nm = s.nm ∧ a.rm = s.rm ∧
      (∀ i, i ≠ 10 → a.nr i = s.nr i) ∧
      (∀ i, i ≠ 80 → i ≠ 81 → a.rr i = s.rr i) ∧
      match counterChoice Δ false z with
      | some w => a.pc = 9 ∧ a.nr 10 = w.val
      | none => match degreeChoice η Δ z with
        | some w => a.pc = 10 ∧ a.nr 10 = w.val
        | none => a.pc = 11 := by
  rw [counterChoice_of_summary z Δ u cu ct,degreeChoice_of_summary z η Δ v dv dt]
  by_cases hcounter : 8*Δ ≤ z.estimated u
  · refine ⟨4,by decide,?_⟩
    simp (config := {contextual := true}) [Function.iterate_succ_apply',arithmeticStep,repairChoiceCode,hp,hh,hθ,hc,hci,hcounter]
  · by_cases hdeg : η*Δ/2 < |degree n z.H v - degree n z.live v|
    · have one : degreeViolationScore z η Δ v = 1 := if_pos hdeg
      refine ⟨7,by decide,?_⟩
      simp (config := {contextual := true}) [Function.iterate_succ_apply',arithmeticStep,repairChoiceCode,hp,hh,hθ,hc,hcounter,hd,hdi,one]
    · have zero : degreeViolationScore z η Δ v = 0 := if_neg hdeg
      refine ⟨5,by decide,?_⟩
      simp (config := {contextual := true}) [Function.iterate_succ_apply',arithmeticStep,repairChoiceCode,hp,hh,hθ,hc,hcounter,hd,zero]

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

open RefreshReplay

private def refreshOpDeletes {n m : ℕ} : RefreshTranscriptOp n m → ℕ
  | .inl _ => 1
  | .inr _ => 0

private def refreshOpCounters {n m : ℕ} : RefreshTranscriptOp n m → ℕ
  | .inl _ => 0
  | .inr (_, b) => if b then 1 else 0

private structure RecordedRefresh {n : ℕ} (G : Graph) (η : ℝ) (s u : RefreshState n)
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

private theorem sampledDeleteKernel_length :
    sampledDeleteKernel.length = 85 := by
  simp [sampledDeleteKernel, delMetaLoadCode, delMetaWriteCode, delCopyCode,
    delDegLinkCode, halfUnlinkKernel, delMidCode]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open scoped Matrix.Norms.L2Operator

namespace AdaptiveRefresh.Main.RAMImplementation

end AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem counterControl_pending {n : ℕ} (Δ η : ℝ) (t : ℕ) (s : RefreshState n)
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

end AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.RAMImplementation

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapParentTable_pair (s : ArithmeticState) (base j cap : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (h1 : s.nr 14 = 1)
    (hc : s.nr 77 = cap) (hj : s.nr 78 = j) (ha : s.nr 79 = base+2*j) (hlt : j < cap) :
    let a := (arithmeticStep heapParentTableKernel)^[7] s
    a.pc = 0 ∧ a.halted = false ∧ a.nr 14 = 1 ∧ a.nr 77 = cap ∧
      a.nr 78 = j+1 ∧ a.nr 79 = base+2*(j+1) ∧
      a.nm = Function.update (Function.update s.nm (base+2*j) j) (base+2*j+1) j ∧
      a.rm = s.rm ∧ a.rr = s.rr ∧ ∀ i, i ≠ 78 → i ≠ 79 → a.nr i = s.nr i := by
  simp [Function.iterate_succ_apply',arithmeticStep,heapParentTableKernel,hpc,hh,h1,hc,hj,ha,hlt.not_ge,
    Nat.mul_add,Nat.add_assoc]
  intro i h78 h79
  simp [h78,h79]

private theorem heapParentTable_fill (s : ArithmeticState) (base start remaining : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (h1 : s.nr 14 = 1)
    (hc : s.nr 77 = start+remaining) (hj : s.nr 78 = start) (ha : s.nr 79 = base+2*start) :
    let a := (arithmeticStep heapParentTableKernel)^[7*remaining+1] s
    a.pc = 7 ∧ a.halted = false ∧ a.rm = s.rm ∧ a.rr = s.rr ∧
      (∀ i, i ≠ 78 → i ≠ 79 → a.nr i = s.nr i) ∧
      (∀ x, 2*start ≤ x → x < 2*(start+remaining) → a.nm (base+x) = x/2) ∧
      ∀ i, i < base+2*start ∨ base+2*(start+remaining) ≤ i → a.nm i = s.nm i := by
  induction remaining generalizing s start with
  | zero =>
    simp [arithmeticStep,heapParentTableKernel,hpc,hh,hc,hj]
    omega
  | succ r ih =>
    obtain ⟨hpc',hh',h1',hc',hj',ha',hm,hr,hrr,hreg⟩ :=
      heapParentTable_pair s base start (start+(r+1)) hpc hh h1 hc hj ha (by omega)
    let t := (arithmeticStep heapParentTableKernel)^[7] s
    obtain ⟨hex,hrun,hrm,hrr',hregs,hin,hout⟩ :=
      ih t (start+1) hpc' hh' h1' (hc'.trans (by omega)) hj' ha'
    dsimp only
    rw [show 7*(r+1)+1 = (7*r+1)+7 by omega,Function.iterate_add_apply]
    refine ⟨hex,hrun,hrm.trans hr,hrr'.trans hrr,fun i a b => (hregs i a b).trans (hreg i a b),?_,?_⟩
    · intro x hlo hhi
      by_cases hnext : 2*(start+1) ≤ x
      · exact hin x hnext (by omega)
      · rw [hout _ (Or.inl (by omega))]
        change ((arithmeticStep heapParentTableKernel)^[7] s).nm _ = _
        rw [hm]
        rcases (show x = 2*start ∨ x = 2*start+1 by omega) with rfl | rfl
        · rw [Function.update_of_ne (by omega),Function.update_self]; omega
        · rw [← Nat.add_assoc,Function.update_self]; omega
    · intro i hi
      rw [hout _ (by omega)]
      change ((arithmeticStep heapParentTableKernel)^[7] s).nm _ = _
      rw [hm,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation.RefreshReplay

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

private theorem degreeChoice_degreeTest {n : ℕ} (η Δ : ℝ) (s : RefreshState n)
    (v : Fin n) (h : degreeChoice η Δ s = some v) :
    η * Δ / 2 < |degree n s.H v - degree n s.live v| := by
  classical
  unfold degreeChoice at h
  have hm := List.mem_of_head? h
  exact of_decide_eq_true (List.mem_filter.mp hm).2

/-- When a pending batch has finished, the next step either stops or records exactly
one contraction. The recorded deletion index refers to the initial edge list. -/
private theorem refreshStep_recorded (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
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

private theorem refreshRun_live_deletion_bounds (K m : ℕ) (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := budgetRefreshRun K m n G η t false S ω i
    s.live.Sublist G ∧ s.deletions ≤ t := by
  induction i with
  | zero => simp [budgetRefreshRun]
  | succ i ih =>
    exact ⟨(refreshStep_bounds K m G η t S ω i _ ih.1 ih.2).1,
      (refreshStep_bounds K m G η t S ω i _ ih.1 ih.2).2.1⟩

end AdaptiveRefresh.Main.RAMImplementation.BudgetReplay

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Deletions only change which dense indices are live. A sampled index
that is still live identifies the original edge even after packed-slot swaps. -/
private theorem SampledGraphInv.reweighted_readOutput {b : SampledBases} {G live : Graph}
    {H : List ℕ} {halves : ℕ → List ℕ} {w : ℕ → ℝ} {s : ArithmeticState}
    (h : SampledGraphInv b G H halves w s.nm s.rm)
    (hlive : ∀ i ∈ H, G.getD i ⟨0,0,0,0⟩ ∈ live)
    (hw : ∀ i ∈ H, 0 ≤ w i) :
    ReweightedSubgraph b.n live (readOutput s) := by
  rw [sampledGraph_readOutput h]
  constructor
  · rw [List.map_map, List.nodup_map_iff_inj_on h.nodupH]
    intro i hi j hj hij
    have hi' := h.memG i hi
    have hj' := h.memG j hj
    change (G.getD i _).id = (G.getD j _).id at hij
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hj',Option.getD_some] at hij
    have hi'' : i < (G.map Edge.id).length := by simpa
    have hj'' : j < (G.map Edge.id).length := by simpa
    exact (List.Nodup.getElem_inj_iff h.validG.1).mp
      (show (G.map Edge.id)[i] = (G.map Edge.id)[j] by simpa using hij)
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi' := h.memG i hi
    have hin : G.getD i ⟨0,0,0,0⟩ ∈ G := by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',Option.getD_some]
      exact List.getElem_mem hi'
    obtain ⟨hu,hv,huv,_⟩ := h.validG.2 _ hin
    exact ⟨hu,hv,huv,hw i hi,_,hlive i hi,rfl,Or.inl ⟨rfl,rfl⟩⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem removeIncidentKernel_length :
    removeIncidentKernel.length = 94 := by
  simp [removeIncidentKernel, removeIncidentHeaderCode, sampledDeleteKernel_length]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem vertexBases_fill (s : ArithmeticState) (n start count table arena stride : ℕ)
    (hc : start+count = n) (hp : s.pc = 0) (hh : s.halted = false)
    (hn : s.nr 100 = n) (h1 : s.nr 133 = 1) (hs : s.nr 134 = stride)
    (hi : s.nr 157 = start) (ha : s.nr 155 = table+start)
    (hb : s.nr 156 = arena+start*stride) :
    let t := (arithmeticStep vertexBasesCode)^[6*count+1] s
    t.pc = 6 ∧ t.halted = false ∧ t.nr 156 = arena+n*stride ∧
      (∀ j, j ≠ 155 → j ≠ 156 → j ≠ 157 → t.nr j = s.nr j) ∧
      t.rr = s.rr ∧ t.rm = s.rm ∧
      (∀ j, start ≤ j → j < n → t.nm (table+j) = arena+j*stride) ∧
      ∀ x, x < table+start ∨ table+n ≤ x → t.nm x = s.nm x := by
  induction count generalizing s start with
  | zero =>
    have he : start = n := by omega
    simp [arithmeticStep,vertexBasesCode,hp,hh,hn,hi,he,hb]
    omega
  | succ count ih =>
    have lt : start < n := by omega
    let t := {s with pc := 0, nm := Function.update s.nm (table+start) (arena+start*stride),
                         nr := Function.update (Function.update (Function.update s.nr 155 (table+start+1)) 156 (arena+(start+1)*stride)) 157 (start+1)}
    have first : (arithmeticStep vertexBasesCode)^[6] s = t := by
      simp [Function.iterate_succ_apply',arithmeticStep,vertexBasesCode,hp,hh,hn,h1,hs,hi,ha,hb,
        lt.not_ge,t,Nat.add_mul,Nat.add_assoc]
    have reg (j : ℕ) (a : j ≠ 155) (b : j ≠ 156) (c : j ≠ 157) : t.nr j = s.nr j := by simp [t,a,b,c]
    obtain ⟨pc,hr,last,regs,rr,rm,vals,frame⟩ := ih t (start+1) (by omega) rfl hh
      ((reg _ (by decide) (by decide) (by decide)).trans hn)
      ((reg _ (by decide) (by decide) (by decide)).trans h1)
      ((reg _ (by decide) (by decide) (by decide)).trans hs) (by simp [t])
      (by simp [t,Nat.add_assoc]) (by simp [t])
    dsimp only
    rw [show 6*(count+1)+1 = (6*count+1)+6 by omega,Function.iterate_add_apply,first]
    refine ⟨pc,hr,last,fun j x y z => (regs j x y z).trans (reg j x y z),rr,rm,?_,?_⟩
    · intro j hlow hhi
      by_cases eq : j = start
      · subst j
        simpa [t] using frame (table+start) (Or.inl (by omega))
      · exact vals j (by omega) hhi
    · intro x hx
      have ne : x ≠ table+start := by omega
      simpa [t,ne] using frame x (by omega)

private theorem forestAddressCode_correct (s : ArithmeticState) (n m table stride : ℕ)
    (hp : s.pc = 0) (hh : s.halted = false) (hz : s.nr 0 = 0) (h1 : s.nr 133 = 1)
    (hn : s.nr 100 = n) (hm : s.nr 111 = m) (hb : s.nr 151 = table) (hs : s.nr 134 = stride) :
    let leaf := table+n
    let dense := leaf+stride
    let links := dense+m
    let arena := links+stride
    let a := (arithmeticStep forestAddressCode)^[6*n+10] s
    a.pc = 15 ∧ a.halted = false ∧ a.rm = s.rm ∧ a.rr = s.rr ∧
      a.nr 120 = table ∧ a.nr 117 = leaf ∧ a.nr 121 = dense ∧ a.nr 122 = dense ∧
      a.nr 118 = links ∧ a.nr 153 = arena ∧ a.nr 156 = arena+n*stride ∧
      (∀ j < n, a.nm (table+j) = arena+j*stride) ∧
      (∀ j, j < table ∨ table+n ≤ j → a.nm j = s.nm j) ∧
      ∀ j, j < 117 ∨ j = 119 ∨ (122 < j ∧ j < 153) ∨ 157 < j → a.nr j = s.nr j := by
  let arena := table+n+stride+m+stride
  let a := {s with pc := 0,nr := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update s.nr 120 table)
    117 (table+n)) 121 (table+n+stride)) 122 (table+n+stride)) 118 (table+n+stride+m)) 153 arena)
    155 table) 156 arena) 157 0}
  have first : (arithmeticStep forestAddressCode)^[9] s = arithmeticAt 9 a := by
    simp [forestAddressCode,placedArithBlock,forestAddressSetup,Function.iterate_succ_apply',arithmeticStep,
      hp,hh,hz,hn,hm,hb,hs,arena,a,arithmeticAt]
  have run := vertexBases_fill a n 0 n table arena stride (by omega) rfl hh
    (by simp [a,hn]) (by simp [a,h1]) (by simp [a,hs]) (by simp [a]) (by simp [a]) (by simp [a])
  obtain ⟨pc,hr,last,reg,rr,rm,vals,frame⟩ := run
  have second := placed_arith_iterate forestAddressSetup vertexBasesCode [] (6*n+1) a hr
  change (arithmeticStep forestAddressCode)^[6*n+1] (arithmeticAt 9 a) = _ at second
  dsimp only
  rw [show 6*n+10 = (6*n+1)+9 by omega,Function.iterate_add_apply,first,second]
  refine ⟨congrArg (9+·) pc,hr,rm,rr,?_,?_,?_,?_,?_,?_,last,fun j hj => vals j (by omega) hj,?_,?_⟩
  all_goals try {exact (reg _ (by decide) (by decide) (by decide)).trans (by simp [a,arena])}
  · intro j hj
    exact frame j (by simpa only [Nat.add_zero] using hj)
  · intro j hj
    have x := reg j (by omega) (by omega) (by omega)
    exact x.trans (by simp only [a,Function.update_of_ne (show j ≠ 157 by omega),
      Function.update_of_ne (show j ≠ 156 by omega),Function.update_of_ne (show j ≠ 155 by omega),
      Function.update_of_ne (show j ≠ 153 by omega),Function.update_of_ne (show j ≠ 118 by omega),
      Function.update_of_ne (show j ≠ 122 by omega),Function.update_of_ne (show j ≠ 121 by omega),
      Function.update_of_ne (show j ≠ 117 by omega),Function.update_of_ne (show j ≠ 120 by omega)])

end AdaptiveRefresh.Main.RAMImplementation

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

private theorem removeIncidentLoopCode_length : removeIncidentLoopCode.length = 93 := by
  simp [removeIncidentLoopCode, removeIncidentKernel_length]

private def instrNoHaltLe93 : ArithmeticInstruction → Bool
  | .natBranch _ _ yes no => decide (yes ≤ 93 ∧ no ≤ 93)
  | .realBranch _ _ yes no => decide (yes ≤ 93 ∧ no ≤ 93)
  | .jump t => decide (t ≤ 93)
  | .halt => false
  | _ => true

private theorem removeIncidentLoopCode_targets_le93 :
    ∀ i ∈ removeIncidentLoopCode, instrNoHaltLe93 i = true := by
  decide

private theorem removeIncident_step_lt93 (s : ArithmeticState)
    (hpc : s.pc < 93) (hh : s.halted = false) :
    let s1 := arithmeticStep removeIncidentKernel s
    s1.pc ≤ 93 ∧ s1.halted = false ∧ arithmeticStep removeIncidentLoopCode s = s1 := by
  have hfit : s.pc < removeIncidentLoopCode.length := by
    rw [removeIncidentLoopCode_length]; exact hpc
  have hgetL : removeIncidentLoopCode[s.pc]? = some removeIncidentLoopCode[s.pc] :=
    List.getElem?_eq_getElem hfit
  have hgetK : removeIncidentKernel[s.pc]? = some removeIncidentLoopCode[s.pc] := by
    rw [← hgetL, removeIncidentLoopCode, List.getElem?_take_of_lt hpc]
  have hchk := removeIncidentLoopCode_targets_le93 _ (List.getElem_mem hfit)
  refine ⟨?_, ?_, ?_⟩
  · cases h : removeIncidentLoopCode[s.pc] <;>
      simp [h, instrNoHaltLe93, Bool.and_eq_true, decide_eq_true_eq] at hchk <;>
      simp [arithmeticStep, hh, hgetK, h] <;>
      (try split) <;> omega
  · cases h : removeIncidentLoopCode[s.pc] <;>
      simp [h, instrNoHaltLe93, Bool.and_eq_true, decide_eq_true_eq] at hchk <;>
      simp [arithmeticStep, hh, hgetK, h]
  · cases h : removeIncidentLoopCode[s.pc] <;>
      simp [arithmeticStep, hh, hgetL, hgetK, h]

private theorem removeIncident_halt_at93 (s : ArithmeticState)
    (hpc : s.pc = 93) (hh : s.halted = false) :
    ∀ n, 1 ≤ n → (arithmeticStep removeIncidentKernel)^[n] s = {s with halted := true} := by
  have hget93 : removeIncidentKernel[93]? = some .halt := by
    simp only [removeIncidentKernel, List.append_assoc]
    rw [List.getElem?_append_right (by simp [removeIncidentHeaderCode])]
    have hlen1 : removeIncidentHeaderCode.length = 7 := rfl
    have hlen2 : (sampledDeleteKernel.map (relocateArithmetic 7)).length = 85 := by
      simp [sampledDeleteKernel_length]
    rw [List.getElem?_append_right (by omega)]
    simp [hlen1, hlen2]
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp [Function.iterate_one, arithmeticStep, hpc, hh, hget93]
    | succ m =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp [arithmeticStep]

private theorem removeIncident_to_exit93 (steps : ℕ) (s : ArithmeticState)
    (hpc : s.pc ≤ 93) (hh : s.halted = false)
    (hhalt : ((arithmeticStep removeIncidentKernel)^[steps] s).halted = true) :
    ∃ k < steps,
      let a := (arithmeticStep removeIncidentLoopCode)^[k] s
      let s' := (arithmeticStep removeIncidentKernel)^[steps] s
      a.pc = 93 ∧ a.halted = false ∧
      a.nr = s'.nr ∧ a.rr = s'.rr ∧ a.nm = s'.nm ∧ a.rm = s'.rm := by
  induction steps generalizing s with
  | zero =>
    simp [hh] at hhalt
  | succ steps ih =>
    by_cases h93 : s.pc = 93
    · have hs' : (arithmeticStep removeIncidentKernel)^[steps + 1] s = {s with halted := true} :=
        removeIncident_halt_at93 s h93 hh (steps + 1) (by omega)
      refine ⟨0, by omega, ?_⟩
      simp [hs', h93, hh]
    · have hlt : s.pc < 93 := by omega
      obtain ⟨hpc1, hh1, heq1⟩ := removeIncident_step_lt93 s hlt hh
      rw [Function.iterate_succ_apply] at hhalt
      obtain ⟨k, hk, hkpc, hkhh, hknr, hkrr, hknm, hkrm⟩ :=
        ih (arithmeticStep removeIncidentKernel s) hpc1 hh1 hhalt
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, heq1]
      exact ⟨hkpc, hkhh, hknr, hkrr, hknm, hkrm⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open MeasureTheory

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem capacity_bits_le_log (m : ℕ) :
    (1 : ℝ) + ((max 2 m).log2 : ℝ) ≤ 2 * logCapacity m := by
  let M := max 2 m
  have hM : 2 ≤ M := le_max_left _ _
  have hpow : (2:ℝ)^M.log2 ≤ (M:ℝ) := by
    exact_mod_cast Nat.log2_self_le (show M ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (M.log2 : ℝ) by positivity)
  change 1 + (M.log2 : ℝ) ≤ 2*(1+Real.log (M:ℝ))
  linarith

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem total_degree_twice_edge_weight {n : ℕ} (H : Graph)
    (hH : ∀ e ∈ H, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) :
    (∑ u : Fin n, degree n H u) = 2 * (H.map Edge.weight).sum := by
  classical
  induction H with
  | nil => simp [degree, SpectralSparsify.Sampling.wDegree, pairWeights]
  | cons e es ih =>
    have he := hH e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v :=
      fun f hf => hH f (by simp [hf])
    let a : Fin n := ⟨e.u, he.1⟩
    let b : Fin n := ⟨e.v, he.2.1⟩
    have hab : a ≠ b := fun hab => he.2.2 (congrArg Fin.val hab)
    have hsplit (u : Fin n) : degree n (e :: es) u =
        (if u = a then e.weight else 0) + (if u = b then e.weight else 0) + degree n es u := by
      rw [degree_eq_incident_weight n _ hH, degree_eq_incident_weight n _ hes]
      simp only [incident, List.filter_cons]
      have ha : e.u = u.val ↔ u = a := ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
      have hb : e.v = u.val ↔ u = b := ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
      by_cases hua : u = a <;> by_cases hub : u = b
      · exact (hab (hua.symm.trans hub)).elim
      all_goals simp [ha, hb, hua, hub, hab, Ne.symm hab, a, b, he.2.2, Ne.symm he.2.2]
    simp only [hsplit, Finset.sum_add_distrib, List.map_cons, List.sum_cons, ih hes]
    simp
    ring

private theorem size_of_uniform_weights {n : ℕ} (H : Graph) (p Δ : ℝ)
    (hp : 0 < p)
    (hH : ∀ e ∈ H, e.u < n ∧ e.v < n ∧ e.u ≠ e.v)
    (hw : ∀ e ∈ H, e.weight = p⁻¹)
    (hdegrees : ∀ v : Fin n, degree n H v ≤ 2 * Δ) :
    (H.length : ℝ) ≤ (n : ℝ) * Δ * p := by
  have hweight : (H.map Edge.weight).sum = H.length * p⁻¹ := by
    have he : H.map Edge.weight = List.replicate H.length p⁻¹ := by
      rw [← List.map_const']
      exact List.map_congr_left hw
    rw [he, List.sum_replicate, nsmul_eq_mul]
  have hsum : (∑ v : Fin n, degree n H v) ≤ (n : ℝ) * (2 * Δ) := by
    calc
      _ ≤ ∑ _ : Fin n, 2 * Δ := Finset.sum_le_sum fun v _ => hdegrees v
      _ = _ := by simp
  rw [total_degree_twice_edge_weight H hH, hweight] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsum hp.le
  have hcancel : p⁻¹ * p = 1 := inv_mul_cancel₀ hp.ne'
  calc
    _ = (2 * ((H.length : ℝ) * p⁻¹) * p) / 2 := by
      rw [mul_assoc 2, mul_assoc (H.length : ℝ), hcancel, mul_one]
      ring
    _ ≤ ((n : ℝ) * (2 * Δ) * p) / 2 := div_le_div_of_nonneg_right hmul (by norm_num)
    _ = _ := by ring

end AdaptiveRefresh.Main.RAMImplementation

end

section

open Filter MeasureTheory AdaptiveRefresh.Main

open scoped Matrix.Norms.L2Operator

namespace AdaptiveRefresh.Main.RAMImplementation.BudgetAdjacency

open AdaptiveRefresh.Main.RAMImplementation.BudgetReplay (refreshRun_live_deletion_bounds)

open AdaptiveRefresh.Main.RAMImplementation.BudgetAnalysis (refreshRun_partition_perm)

private theorem refreshStep_applyCounterControl (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (s : RefreshState n) :
    budgetRefreshStep K m n G η t false S ω i s =
      applyCounterControl (budgetSamplingRate K m η (initialMaxDegree n G)) (ω i) s
        (counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))) := by
  cases hst : s.stopped
  · cases hpend : s.pending with
    | cons e es => simp [budgetRefreshStep, counterControl, applyCounterControl, hst, hpend]
    | nil =>
      simp only [budgetRefreshStep, counterControl, hst, Bool.false_eq_true, ↓reduceIte, hpend,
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
  · simp [budgetRefreshStep, counterControl, applyCounterControl, hst]

open MeasureTheory

private theorem counterRunControl_sample_mem (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ) (S : Strategy)
    (ω : ℕ → ℝ) (i : ℕ) (e : Edge) (es : Graph)
    (h : counterRunControl K m (n := n) G η t S i ω = .sample e es) : e ∈ G := by
  let s := budgetRefreshRun K m n G η t false S ω i
  have hp := counterControl_pending (initialMaxDegree n G) η t s
    (decodeDeleteResponse (S (counterStrategyInput s)))
  change (match counterRunControl K m (n := n) G η t S i ω with
    | .sample e es => s.pending = e :: es
    | .refresh _ _ _ => s.pending = []
    | _ => True) at hp
  rw [h] at hp
  have hmem : e ∈ s.transient ++ s.pending := by simp [hp]
  have hLive : e ∈ s.live := (refreshRun_partition_perm K m G η t S ω i).mem_iff.mp hmem
  exact (refreshRun_live_deletion_bounds K m n G η t S ω i).1.subset hLive

end AdaptiveRefresh.Main.RAMImplementation.BudgetAdjacency

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Initialize the one immutable parent template shared by the edge trees
and both repair heaps, with an explicit frame for all other tables. -/
private theorem forestParentCode_correct (s : ArithmeticState) (base width : ℕ)
    (hp : s.pc = 0) (hh : s.halted = false) (hz : s.nr 0 = 0)
    (hb : s.nr 118 = base) (hw : s.nr 113 = width) :
    let t := (arithmeticStep forestParentCode)^[7*width+5] s
    t.pc = 11 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ r, r ≠ 14 → r ≠ 77 → r ≠ 78 → r ≠ 79 → t.nr r = s.nr r) ∧
      (∀ j < width*2, t.nm (base+j) = j/2) ∧
      ∀ j, j < base ∨ base+width*2 ≤ j → t.nm j = s.nm j := by
  let a := {s with pc := 0,nr := Function.update (Function.update (Function.update
    (Function.update s.nr 14 1) 77 width) 78 0) 79 base}
  have first : (arithmeticStep forestParentCode)^[4] s = arithmeticAt 4 a := by
    simp [forestParentCode,placedArithBlock,parentSetup,Function.iterate_succ_apply',arithmeticStep,
      hp,hh,hz,hb,hw,arithmeticAt,a]
  obtain ⟨pc,hr,rm,rr,reg,vals,frame⟩ :=
    heapParentTable_fill a base 0 width rfl hh (by simp [a]) (by simp [a]) (by simp [a]) (by simp [a])
  have last := placed_arith_iterate parentSetup heapParentTableKernel [] (7*width+1) a hr
  change (arithmeticStep forestParentCode)^[7*width+1] (arithmeticAt 4 a) = _ at last
  dsimp only
  rw [show 7*width+5 = (7*width+1)+4 by omega,Function.iterate_add_apply,first,last]
  refine ⟨congrArg (4+·) pc,hr,rm,rr,?_,?_,?_⟩
  · intro r h1 h2 h3 h4
    exact (reg r h3 h4).trans (by simp [a,h1,h2,h3,h4])
  · intro j hj
    exact vals j (by omega) (by omega)
  · intro j hj
    exact frame j (by omega)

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

private theorem budget_sampled_edge_weights (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (hG : ValidGraph n G) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    ∀ e ∈ (budgetRefreshRun K m n G η t false S ω i).H,
      e.u < n ∧ e.v < n ∧ e.u ≠ e.v ∧ e.weight = p⁻¹ := by
  dsimp only
  induction i with
  | zero => simp [budgetRefreshRun]
  | succ i ih =>
    let s := budgetRefreshRun K m n G η t false S ω i
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let a := BudgetAdjacency.counterRunControl K m (n := n) G η t S i ω
    have hs : budgetRefreshRun K m n G η t false S ω (i + 1) =
        applyCounterControl p (ω i) s a :=
      BudgetAdjacency.refreshStep_applyCounterControl K m n G η t S ω i s
    rw [hs]
    cases ha : a with
    | idle | stop => exact ih
    | refresh u flag id =>
      intro e he
      have hm : e ∈ s.H := by
        cases id <;>
          exact List.mem_of_mem_filter he
      exact ih e hm
    | sample e es =>
      by_cases hω : ω i < p
      · intro f hf
        have hmem : f ∈ s.H ++ [{e with weight := p⁻¹}] := by
          simpa [applyCounterControl, hω] using hf
        rcases List.mem_append.mp hmem with h | h
        · exact ih f h
        · have he := hG.2 e (BudgetAdjacency.counterRunControl_sample_mem K m G η t S ω i e es ha)
          have hf' := List.mem_singleton.mp h
          subst f
          exact ⟨he.1, he.2.1, he.2.2.1, rfl⟩
      · simpa [applyCounterControl, hω] using ih

private theorem budget_completed_refresh_size_bound (K m n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hg : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : η ≤ 1/2) (hΔ : 0 ≤ initialMaxDegree n G)
    (hp : 0 < budgetSamplingRate K m η (initialMaxDegree n G)) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (hcompleted : Completed η (initialMaxDegree n G) false (budgetRefreshRun K m n G η t false S ω i)) :
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    ((budgetRefreshRun K m n G η t false S ω i).H.length : ℝ) ≤ (n : ℝ) * initialMaxDegree n G * p := by
  let s := budgetRefreshRun K m n G η t false S ω i
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  have he := budget_sampled_edge_weights K m G η t hg S ω i
  change (s.H.length : ℝ) ≤ (n : ℝ) * Δ * p
  refine size_of_uniform_weights s.H p Δ hp
    (fun e hm => let h := he e hm; ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun e hm => (he e hm).2.2.2) ?_
  intro v
  have hdeg := le_trans (le_abs_self _) (BudgetAnalysis.completed_degree_error s η Δ hcompleted v)
  have hlive := degree_of_live_supported_le_initial n G s.live v hg hw
    (BudgetReplay.refreshRun_live_deletion_bounds K m n G η t S ω i).1
  nlinarith [mul_le_mul_of_nonneg_right hη hΔ]

/-- The same size constant works for the sampled and the exact storage branches. -/
private theorem budget_completed_sizeBudget (K n m : ℕ) (B : ResourceBounds) (G : Graph) (η : ℝ) (T : ℕ)
    (hg : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : η ≤ 1/2) (hd : 0 < initialMaxDegree n G)
    (hp : 0 < budgetSamplingRate K m η (initialMaxDegree n G))
    (S : Strategy) (ω : ℕ → ℝ) (i : ℕ)
    (hc : Completed η (initialMaxDegree n G) false (budgetRefreshRun K m n G η T false S ω i))
    (hB : B.sizeConstant = (10^4:ℝ) * (4*K))
    (hlog : B.sizeLogExponent = 2) (hacc : B.sizeAccuracyExponent = 2) :
    ((budgetRefreshRun K m n G η T false S ω i).H.length : ℝ) ≤ sizeBudget B n m η := by
  let Δ := initialMaxDegree n G
  let p := budgetSamplingRate K m η Δ
  let b : ℝ := 1+((max 2 m).log2 : ℝ)
  have hsize := budget_completed_refresh_size_bound K m n G η T hg hw hη hd.le hp S ω i hc
  dsimp only at hsize
  refine hsize.trans ?_
  have hb : b ≤ 2*logCapacity m := capacity_bits_le_log m
  have hr : p ≤ (10^4:ℝ)*(K:ℝ)*Δ⁻¹*η⁻¹^2*b^2 := min_le_right _ _
  rw [sizeBudget,hB,hlog,hacc]
  change (n:ℝ)*Δ*p ≤ _
  calc
    _ ≤ (n:ℝ)*Δ*((10^4:ℝ)*(K:ℝ)*Δ⁻¹*η⁻¹^2*b^2) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (10^4:ℝ)*K*n*b^2*η⁻¹^2 := by field_simp [show Δ ≠ 0 from hd.ne'] <;> ring
    _ ≤ (10^4:ℝ)*K*n*(2*logCapacity m)^2*η⁻¹^2 := by gcongr
    _ = _ := by ring

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- On the sampled branch the inverse sampling weight recovers the original
degree bound. This avoids a second pass over the input edges. -/
private theorem unclipped_delta_from_weight (K m : ℕ) (η Δ : ℝ) (hK : 1 ≤ K)
    (hη : 0 < η) (hΔ : 0 < Δ) (hs : budgetSamplingRate K m η Δ ≠ 1) :
    (10000*(K:ℝ)) * ((1+((max 2 m).log2 : ℝ))^2) / (η*η) *
        (budgetSamplingRate K m η Δ)⁻¹ = Δ := by
  unfold budgetSamplingRate at hs ⊢
  rw [min_eq_right (le_of_lt (lt_of_not_ge (fun h => hs (min_eq_left h))))]
  have hKn : (K:ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hb : (1+((max 2 m).log2 : ℝ)) ≠ 0 := by positivity
  field_simp [hKn,hη.ne',hΔ.ne',hb] <;> ring

private theorem forestParamCode_correct (K m : ℕ) (η Δ : ℝ) (s : ArithmeticState)
    (hK : 1 ≤ K) (hη : 0 < η) (hΔ : 0 < Δ) (hs : budgetSamplingRate K m η Δ ≠ 1)
    (hp : s.pc = 0) (hh : s.halted = false) (he : s.rr 45 = η)
    (hd : s.nr 16 = (max 2 m).log2) (hl : s.nr 17 = 2^(max 2 m).log2)
    (hr : s.rr 60 = ((max 2 m).log2 : ℝ)) (hw : s.rr 20 = (budgetSamplingRate K m η Δ)⁻¹) :
    let d := (max 2 m).log2+1
    let t := (arithmeticStep (forestParamCode K))^[17] s
    t.pc = 17 ∧ t.halted = false ∧ t.nr 114 = d ∧ t.nr 113 = 2^d ∧
      t.nr 134 = 2*2^d ∧ t.rr 140 = 8*Δ ∧ t.rr 141 = η*Δ/2 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ j, j ≠ 113 → j ≠ 114 → j ≠ 133 → j ≠ 134 → t.nr j = s.nr j) ∧
      (∀ j, j ≠ 140 → j ≠ 141 → j ≠ 143 → j ≠ 144 → t.rr j = s.rr j) := by
  have ht := unclipped_delta_from_weight K m η Δ hK hη hΔ hs
  rw [pow_two] at ht
  simp (config := {contextual := true}) [Function.iterate_succ_apply',arithmeticStep,
    forestParamCode,hp,hh,he,hd,hl,hr,hw,ht,pow_succ,two_mul,Nat.mul_two]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- The logarithm kernel already computes the power of two used as the
heap leaf offset. Register 17 doubles one instruction before register 16
increments, at PC 8. -/
private def PowerRegs (s : ArithmeticState) : Prop :=
  s.pc ≤ 11 ∧ s.nr 0 = 0 ∧ (1 ≤ s.pc → s.pc ≤ 2 → s.nr 16 = 0) ∧
  (3 ≤ s.pc → s.nr 17 = 2^(s.nr 16 + (if s.pc = 8 then 1 else 0))) ∧
  (4 ≤ s.pc → s.nr 18 = 1) ∧
  (s.pc = 6 ∨ s.pc = 7 → s.nr 19 = s.nr 17+s.nr 17)

private theorem powerRegs_step (s : ArithmeticState) (hr : PowerRegs s) :
    PowerRegs (arithmeticStep log2Kernel s) := by
  by_cases hh : s.halted = true
  · simpa [arithmeticStep,hh] using hr
  have hrun : s.halted = false := Bool.eq_false_iff.mpr hh
  obtain ⟨hb,hz,h16,h17,h18,h19⟩ := hr
  have casesPC : s.pc = 0 ∨ s.pc = 1 ∨ s.pc = 2 ∨ s.pc = 3 ∨ s.pc = 4 ∨
      s.pc = 5 ∨ s.pc = 6 ∨ s.pc = 7 ∨ s.pc = 8 ∨ s.pc = 9 ∨ s.pc = 10 ∨ s.pc = 11 := by omega
  rcases casesPC with h|h|h|h|h|h|h|h|h|h|h|h <;>
    simp [PowerRegs,h,arithmeticStep,hrun,log2Kernel,hz] at * <;>
    first | assumption | omega | (split <;> simp_all [pow_succ] <;> omega) | (simp_all [pow_succ] <;> omega)

private theorem log2Kernel_heapCapacity (M : ℕ) (hM : 1 ≤ M) (s : ArithmeticState)
    (hp : s.pc = 0) (hh : s.halted = false) (hz : s.nr 0 = 0) (h15 : s.nr 15 = M) :
    ∃ k ≤ 6*(M.log2+1)+5, let t := (arithmeticStep log2Kernel)^[k] s
      t.pc = 11 ∧ t.halted = false ∧ t.nr 16 = M.log2 ∧ t.nr 17 = 2^M.log2 ∧ t.rr 60 = (M.log2 : ℝ) ∧
      (∀ r, r < 16 ∨ 20 ≤ r → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 61 → t.rr r = s.rr r) ∧ t.nm = s.nm ∧ t.rm = s.rm := by
  obtain ⟨k,hk,pc,hr,depth,realDepth,regs,reals,nm,rm⟩ := log2Kernel_correct M hM s hp hh hz h15
  have invariant (j : ℕ) : PowerRegs ((arithmeticStep log2Kernel)^[j] s) := by
    induction j with
    | zero => simp [PowerRegs,hp,hz]
    | succ j ih => rw [Function.iterate_succ_apply']; exact powerRegs_step _ ih
  have powReg := (invariant k).2.2.2.1 (by rw [pc]; decide)
  refine ⟨k,hk,pc,hr,depth,?_,realDepth,regs,reals,nm,rm⟩
  simpa [pc,depth] using powReg

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem forestCapacityCode_full (K m : ℕ) (η Δ : ℝ) (s : ArithmeticState)
    (hK : 1 ≤ K) (hη : 0 < η) (hΔ : 0 < Δ) (hs : budgetSamplingRate K m η Δ ≠ 1)
    (hp : s.pc = 0) (hh : s.halted = false) (hz : s.nr 0 = 0)
    (hm : s.nr 15 = max 2 m) (he : s.rr 45 = η) (hw : s.rr 20 = (budgetSamplingRate K m η Δ)⁻¹) :
    let d := (max 2 m).log2 + 1
    ∃ k ≤ 6 * d + 22, let t := (arithmeticStep (forestCapacityCode K))^[k] s
      t.pc = 28 ∧ t.halted = false ∧ t.nr 114 = d ∧ t.nr 113 = 2^d ∧
      t.nr 133 = 1 ∧ t.nr 134 = 2 * 2^d ∧ t.rr 140 = 8 * Δ ∧ t.rr 141 = η * Δ / 2 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ j, (j < 16 ∨ 20 ≤ j) → j ≠ 113 → j ≠ 114 → j ≠ 133 → j ≠ 134 → t.nr j = s.nr j) ∧
      (∀ j, j ≠ 60 → j ≠ 61 → j ≠ 140 → j ≠ 141 → j ≠ 143 → j ≠ 144 → t.rr j = s.rr j) := by
  obtain ⟨k, hk, pc, hr, hd, hl, hreal, nregs, rregs, hnm, hrm⟩ :=
    log2Kernel_heapCapacity _ (by omega : 1 ≤ max 2 m) s hp hh hz hm
  let v := (arithmeticStep log2Kernel)^[k] s
  change v.pc = 11 at pc
  let a := {v with pc := 0}
  obtain ⟨ap, ah, ad, al, as', ac, ag, am, ar, an, arr⟩ := forestParamCode_correct K m η Δ a hK hη hΔ hs
    rfl hr ((rregs 45 (by decide) (by decide)).trans he) hd hl hreal ((rregs 20 (by decide) (by decide)).trans hw)
  have h133 : ((arithmeticStep (forestParamCode K))^[17] a).nr 133 = 1 := by
    have ha : a.halted = false := hr
    have hp0 : a.pc = 0 := rfl
    simp [Function.iterate_succ_apply', arithmeticStep, forestParamCode, ha, hp0]
  have first := placed_arith_iterate [] log2Kernel ((forestParamCode K).map (relocateArithmetic 11)) k s hr
  have same : log2Kernel.map (relocateArithmetic 0) = log2Kernel := rfl
  have before : (arithmeticStep (forestCapacityCode K))^[k] s = v := by
    simpa [forestCapacityCode, placedArithBlock, same, arithmeticAt,
      show log2Kernel.length = 11 from rfl, v] using first
  have last := placed_arith_iterate log2Kernel (forestParamCode K) [] 17 a ah
  have start : arithmeticAt log2Kernel.length a = v := by
    simp [a, arithmeticAt, show log2Kernel.length = 11 from rfl, ← pc]
  rw [start] at last
  refine ⟨17 + k, by omega, ?_⟩
  dsimp only
  rw [Function.iterate_add_apply, before]
  change (arithmeticStep (forestCapacityCode K))^[17] v = _ at last
  rw [last]
  exact ⟨congrArg (11 + ·) ap, ah, ad, al, h133, as', ac, ag, am.trans hnm, ar.trans hrm,
    fun j h a b c d => (an _ a b c d).trans (nregs _ h),
    fun j a b c d e f => (arr _ c d e f).trans (rregs _ a b)⟩

private theorem relocateArithmetic_zero (x : ArithmeticInstruction) :
    relocateArithmetic 0 x = x := by
  cases x <;> simp [relocateArithmetic]

private theorem map_relocateArithmetic_zero (l : List ArithmeticInstruction) :
    l.map (relocateArithmetic 0) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [relocateArithmetic_zero, ih]

private theorem forestCapacityCode_len (K : ℕ) : (forestCapacityCode K).length = 28 := by
  simp [forestCapacityCode, placedArithBlock, log2Kernel, forestParamCode]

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

private theorem initialMaxDegree_pos {n : ℕ} {G : Graph} (hg : ValidGraph n G)
    (hw : ∀ e ∈ G, e.weight = 1) (hdense : n < G.length) :
    0 < initialMaxDegree n G := by
  have hne : G ≠ [] := by rintro rfl; simp at hdense
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil G hne
  have heu := (hg.2 e he).1
  rw [initialMaxDegree_eq_natMax n G hg hw]
  have hinc : e ∈ incident G e.u := List.mem_filter.mpr ⟨he, by simp⟩
  have hpos : 0 < (incident G e.u).length := List.length_pos_of_mem hinc
  have hle : (incident G e.u).length ≤ ((List.range n).map fun u => (incident G u).length).foldl max 0 :=
    mem_le_foldl_max_nat (List.mem_map.mpr ⟨e.u, List.mem_range.mpr heu, rfl⟩)
  exact_mod_cast lt_of_lt_of_le hpos hle

set_option maxHeartbeats 2000000 in
private theorem forestBuildArith_correct (K n m : ℕ) (G : Graph) (H : List ℕ) (halves : ℕ → List ℕ)
    (w : ℕ → ℝ) (η : ℝ) (s : ArithmeticState)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (h15 : s.nr 15 = max 2 m) (hn : s.nr 100 = n)
    (h108 : s.nr 108 = (canonicalSampledBases n m).edgeUBase)
    (h109 : s.nr 109 = (canonicalSampledBases n m).edgeVBase)
    (hmreg : s.nr 111 = m) (hG : s.nr 112 = G.length)
    (h119le : (canonicalSampledBases n m).halfEdgeIdxBase + 2 * m + n + 1 ≤ s.nr 151)
    (h45 : s.rr 45 = η) (h20 : s.rr 20 = (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹)
    (hinv : SampledGraphInv (canonicalSampledBases n m) G H halves w s.nm s.rm)
    (hzero : ∀ j, m ≤ j → s.rm j = 0) :
    let d := (max 2 m).log2 + 1
    let stride := 2 * 2^d
    let table := s.nr 151
    let leaf := table + n
    let dense := leaf + stride
    let links := dense + m
    let arena := links + stride
    let Δ := initialMaxDegree n G
    ∃ k ≤ (6 * d + 22) + (6 * n + 10) + (7 * 2^d + 5) + (8 * G.length + 2) +
        ((24 * (d + 1) + 24) * G.length + 3),
      let t := (arithmeticStep (forestBuildArith K))^[k] s
      t.pc = 111 ∧ t.halted = false ∧
      t.nr 0 = 0 ∧ t.nr 100 = n ∧ t.nr 111 = m ∧ t.nr 112 = G.length ∧
      t.nr 113 = 2^d ∧ t.nr 114 = d ∧ t.nr 117 = leaf ∧ t.nr 118 = links ∧
      t.nr 120 = table ∧ t.nr 121 = dense ∧ t.nr 122 = dense ∧
      t.nr 133 = 1 ∧ t.nr 134 = stride ∧ t.nr 151 = table ∧
      t.nr 153 = arena ∧ t.nr 156 = arena + n * stride ∧
      (∀ r, r ≠ 14 → r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 19 → (r < 70 ∨ 79 < r) →
        r ≠ 113 → r ≠ 114 → r ≠ 117 → r ≠ 118 → r ≠ 120 → r ≠ 121 → r ≠ 122 →
        r ≠ 133 → r ≠ 134 → r ≠ 150 → r ≠ 153 → r ≠ 154 → r ≠ 155 → r ≠ 156 → r ≠ 157 →
        t.nr r = s.nr r) ∧
      t.rr 20 = (budgetSamplingRate K m η Δ)⁻¹ ∧ t.rr 45 = η ∧
      t.rr 140 = 8 * Δ ∧ t.rr 141 = η * Δ / 2 ∧
      (∀ r, r ≠ 60 → r ≠ 61 → r ≠ 70 → r ≠ 71 → r ≠ 140 → r ≠ 141 → r ≠ 143 → r ≠ 144 →
        t.rr r = s.rr r) ∧
      (∀ j < n, t.nm (table + j) = vertexTreeBase arena d j) ∧
      (∀ x < 2^d * 2, t.nm (links + x) = x / 2) ∧
      (∀ j < G.length, t.nm (leaf + (2^d + j)) = j ∧ t.nm (dense + j) = 2^d + j) ∧
      IncidentForestInv n arena d (incidentForestMask G d (fun j => decide (j < G.length))) t.nm t.rm ∧
      (∀ j, (j < table ∨ arena + n * stride ≤ j) → t.nm j = s.nm j) ∧
      (∀ j, (j < arena ∨ arena + n * stride ≤ j) → t.rm j = s.rm j) := by
  dsimp only
  let d := (max 2 m).log2 + 1
  let stride := 2 * 2^d
  let table := s.nr 151
  let leaf := table + n
  let dense := leaf + stride
  let links := dense + m
  let arena := links + stride
  let Δ := initialMaxDegree n G
  let F := forestBuildArith K
  have hΔ : 0 < Δ := initialMaxDegree_pos hg hw hdense
  have hm_pow : m < 2^d := by
    dsimp only [d]
    rw [Nat.log2_eq_log_two]
    exact lt_of_le_of_lt (le_max_right 2 m) (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (max 2 m))
  have hlen_pow : G.length ≤ 2^d := by omega
  have hdisj := canonicalSampledBases_disjoint n m
  have h_ut_table : (canonicalSampledBases n m).edgeUBase + G.length ≤ table := by
    have := hdisj.hedgeV; have := hdisj.hhalfIdx; omega
  have h_vt_table : (canonicalSampledBases n m).edgeVBase + G.length ≤ table := by
    have := hdisj.hhalfIdx; omega
  have hm_table : m ≤ table := by
    have := hdisj.hedgeU; have := hdisj.hedgeV; have := hdisj.hhalfIdx; omega
  -- 1. forestCapacityCode K (offset 0, length 28)
  obtain ⟨k1, hk1, pc1, hr1, n114_1, n113_1, n133_1, n134_1, r140_1, r141_1, nm1, rm1, nr1, rr1⟩ :=
    forestCapacityCode_full K m η Δ s hK hη hΔ hnp hp hh hz h15 h45 h20
  let s1 := (arithmeticStep (forestCapacityCode K))^[k1] s
  have run1 : (arithmeticStep F)^[k1] s = s1 := by
    have lay1 : placedArithBlock ([] : List ArithmeticInstruction) (forestCapacityCode K)
        (forestAddressCode.map (relocateArithmetic 28) ++
          forestParentCode.map (relocateArithmetic 43) ++
          forestLeafTablesCode.map (relocateArithmetic 54) ++
          buildForestEntry.map (relocateArithmetic 63)) = F := by
      dsimp only [placedArithBlock]
      rw [List.length_nil, map_relocateArithmetic_zero]
      simp only [F, forestBuildArith, List.nil_append, List.append_assoc]
    have pl1 := placed_arith_iterate [] (forestCapacityCode K)
      (forestAddressCode.map (relocateArithmetic 28) ++
        forestParentCode.map (relocateArithmetic 43) ++
        forestLeafTablesCode.map (relocateArithmetic 54) ++
        buildForestEntry.map (relocateArithmetic 63)) k1 s hr1
    rw [lay1] at pl1
    simpa [arithmeticAt, map_relocateArithmetic_zero] using pl1
  -- 2. forestAddressCode (offset 28, length 15)
  let a2 := {s1 with pc := 0}
  have addr := forestAddressCode_correct a2 n m table stride rfl hr1
    ((nr1 0 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)).trans hz)
    n133_1
    ((nr1 100 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)).trans hn)
    ((nr1 111 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)).trans hmreg)
    (nr1 151 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide))
    n134_1
  let s2 := (arithmeticStep forestAddressCode)^[6 * n + 10] a2
  obtain ⟨pc2, hr2, rm2, rr2, r120_2, r117_2, r121_2, r122_2, r118_2, r153_2, r156_2,
    ptrs2, nmframe2, nr2⟩ := addr
  have run2 : (arithmeticStep F)^[6 * n + 10] s1 = arithmeticAt 28 s2 := by
    let suf2 := forestParentCode.map (relocateArithmetic 43) ++
      forestLeafTablesCode.map (relocateArithmetic 54) ++ buildForestEntry.map (relocateArithmetic 63)
    have lay2 : placedArithBlock (forestCapacityCode K) forestAddressCode suf2 = F := by
      dsimp only [placedArithBlock]
      rw [forestCapacityCode_len]
      simp only [F, forestBuildArith, suf2, List.append_assoc]
    have pl2 := placed_arith_iterate (forestCapacityCode K) forestAddressCode suf2 (6 * n + 10) a2 hr2
    rw [lay2, forestCapacityCode_len] at pl2
    have hpc1 : s1.pc = 28 := pc1
    have init2 : arithmeticAt 28 a2 = s1 := by
      have hsub : arithmeticAt 28 a2 = {s1 with pc := 28} := by simp [a2, arithmeticAt]
      rw [hsub, ← hpc1]
    rwa [init2] at pl2
  -- 3. forestParentCode (offset 43, length 11)
  let b3 := forestCapacityCode K ++ forestAddressCode.map (relocateArithmetic 28)
  have hb3len : b3.length = 43 := by
    simp [b3, forestCapacityCode_len, show forestAddressCode.length = 15 from rfl]
  let a3 := {s2 with pc := 0}
  have parent := forestParentCode_correct a3 links (2^d) rfl hr2
    ((nr2 0 (by decide)).trans ((nr1 0 (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)).trans hz))
    r118_2 ((nr2 113 (by decide)).trans n113_1)
  let s3 := (arithmeticStep forestParentCode)^[7 * 2^d + 5] a3
  obtain ⟨pc3, hr3, rm3, rr3, nr3, parents3, nmframe3⟩ := parent
  have run3 : (arithmeticStep F)^[7 * 2^d + 5] (arithmeticAt 28 s2) = arithmeticAt 43 s3 := by
    let suf3 := forestLeafTablesCode.map (relocateArithmetic 54) ++ buildForestEntry.map (relocateArithmetic 63)
    have lay3 : placedArithBlock b3 forestParentCode suf3 = F := by
      dsimp only [placedArithBlock]
      rw [hb3len]
      simp only [F, forestBuildArith, b3, suf3, List.append_assoc]
    have pl3 := placed_arith_iterate b3 forestParentCode suf3 (7 * 2^d + 5) a3 hr3
    rw [lay3, hb3len] at pl3
    have hpc2 : s2.pc = 15 := pc2
    have init3 : arithmeticAt 43 a3 = arithmeticAt 28 s2 := by simp [a3, arithmeticAt, hpc2]
    rwa [init3] at pl3
  -- 4. forestLeafTablesCode (offset 54, length 9)
  let b4 := b3 ++ forestParentCode.map (relocateArithmetic 43)
  have hb4len : b4.length = 54 := by
    simp [b4, hb3len, show forestParentCode.length = 11 from rfl]
  let a4 := {s3 with pc := 0}
  have n133_3 : s3.nr 133 = 1 :=
    (nr3 133 (by decide) (by decide) (by decide) (by decide)).trans ((nr2 133 (by decide)).trans n133_1)
  have n112_3 : s3.nr 112 = G.length :=
    (nr3 112 (by decide) (by decide) (by decide) (by decide)).trans ((nr2 112 (by decide)).trans
      ((nr1 112 (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)).trans hG))
  have n113_3 : s3.nr 113 = 2^d :=
    (nr3 113 (by decide) (by decide) (by decide) (by decide)).trans ((nr2 113 (by decide)).trans n113_1)
  have n117_3 : s3.nr 117 = leaf := (nr3 117 (by decide) (by decide) (by decide) (by decide)).trans r117_2
  have n121_3 : s3.nr 121 = dense := (nr3 121 (by decide) (by decide) (by decide) (by decide)).trans r121_2
  have leafTab := forestLeafTablesCode_correct a4 G.length (2^d) leaf dense hlen_pow
    (by dsimp [dense, stride]; omega) rfl hr3 n133_3 n112_3 n113_3 n117_3 n121_3
  let s4 := (arithmeticStep forestLeafTablesCode)^[8 * G.length + 2] a4
  obtain ⟨pc4, hr4, rr4, rm4, nr4, leaves4, nmframe4⟩ := leafTab
  have run4 : (arithmeticStep F)^[8 * G.length + 2] (arithmeticAt 43 s3) = arithmeticAt 54 s4 := by
    let suf4 := buildForestEntry.map (relocateArithmetic 63)
    have lay4 : placedArithBlock b4 forestLeafTablesCode suf4 = F := by
      dsimp only [placedArithBlock]
      rw [hb4len]
      simp only [F, forestBuildArith, b4, b3, suf4, List.append_assoc]
    have pl4 := placed_arith_iterate b4 forestLeafTablesCode suf4 (8 * G.length + 2) a4 hr4
    rw [lay4, hb4len] at pl4
    have hpc3 : s3.pc = 11 := pc3
    have init4 : arithmeticAt 54 a4 = arithmeticAt 43 s3 := by simp [a4, arithmeticAt, hpc3]
    rwa [init4] at pl4
  -- 5. buildForestEntry (offset 63, length 48)
  let b5 := b4 ++ forestLeafTablesCode.map (relocateArithmetic 54)
  have hb5len : b5.length = 63 := by
    simp [b5, hb4len, show forestLeafTablesCode.length = 9 from rfl]
  let a5 := {s4 with pc := 0}
  have h15_n (r : ℕ) (h14 : r ≠ 14) (h16 : r ≠ 16) (h17 : r ≠ 17) (h18 : r ≠ 18) (h19 : r ≠ 19)
      (h70 : r < 70 ∨ 79 < r) (h113 : r ≠ 113) (h114 : r ≠ 114) (h117 : r ≠ 117) (h118 : r ≠ 118)
      (h120 : r ≠ 120) (h121 : r ≠ 121) (h122 : r ≠ 122) (h133 : r ≠ 133) (h134 : r ≠ 134)
      (h150 : r ≠ 150) (h153 : r ≠ 153) (h154 : r ≠ 154) (h155 : r ≠ 155) (h156 : r ≠ 156) (h157 : r ≠ 157) :
      s4.nr r = s.nr r := by
    have ha4 : s4.nr r = s3.nr r := nr4 r h150 h154 h155
    have ha3 : s3.nr r = s2.nr r := nr3 r h14 (by omega) (by omega) (by omega)
    have ha2 : s2.nr r = s1.nr r := nr2 r (by omega)
    have ha1 : s1.nr r = s.nr r := nr1 r (by omega) h113 h114 h133 h134
    exact ha4.trans (ha3.trans (ha2.trans ha1))
  have s4_nm_below (x : ℕ) (hx : x < table) : s4.nm x = s.nm x := by
    have f4 := nmframe4 x (Or.inl (by dsimp [leaf]; omega)) (Or.inl (by dsimp [dense, leaf]; omega))
    have f3 := nmframe3 x (Or.inl (by dsimp [links, dense, leaf]; omega))
    have f2 := nmframe2 x (Or.inl hx)
    exact f4.trans (f3.trans (f2.trans (congrFun nm1 x)))
  have s4_ptrs (v : ℕ) (hv : v < n) : s4.nm (table + v) = vertexTreeBase arena d v := by
    have f4 := nmframe4 (table + v) (Or.inl (by dsimp [leaf]; omega)) (Or.inl (by dsimp [dense, leaf]; omega))
    have f3 := nmframe3 (table + v) (Or.inl (by dsimp [links, dense, leaf]; omega))
    have hpt := f4.trans (f3.trans (ptrs2 v hv))
    dsimp only [vertexTreeBase]
    rw [show arena = table + n + 2 * 2^d + m + 2 * 2^d from rfl,
      show (2^d * 2 : ℕ) = 2 * 2^d from Nat.mul_comm (2^d) 2]
    exact hpt
  have s4_parents (x : ℕ) (hx : x < 2^d * 2) : s4.nm (links + x) = x / 2 := by
    have f4 := nmframe4 (links + x) (Or.inr (by dsimp [links, dense, leaf, stride]; omega))
      (Or.inr (by dsimp [links, dense]; omega))
    exact f4.trans (parents3 x hx)
  have s4_zero (j : ℕ) (hj : arena ≤ j) : s4.rm j = 0 := by
    have hrm_eq : s4.rm j = s.rm j := by
      rw [congrFun rm4 j, congrFun rm3 j, congrFun rm2 j, congrFun rm1 j]
    rw [hrm_eq]
    exact hzero j (by dsimp [arena, links, dense, leaf] at hj; omega)
  obtain ⟨k5, hk5, pc5, hr5, inv5, nr5, rr5, frames5⟩ :=
    buildForestEntry_correct n arena d (canonicalSampledBases n m).edgeUBase
      (canonicalSampledBases n m).edgeVBase table links G hg hlen_pow
      (by dsimp [arena, links, dense, leaf]; omega) (by dsimp [arena, links, dense, leaf]; omega)
      (by dsimp [arena, links, dense, leaf]; omega) (by dsimp [arena, stride]; omega)
      a5 rfl hr4
      (h15_n 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans hz)
      ((nr4 133 (by decide) (by decide) (by decide)).trans n133_3)
      ((nr4 112 (by decide) (by decide) (by decide)).trans n112_3)
      ((nr4 113 (by decide) (by decide) (by decide)).trans n113_3)
      ((nr4 120 (by decide) (by decide) (by decide)).trans ((nr3 120 (by decide) (by decide) (by decide) (by decide)).trans r120_2))
      ((nr4 118 (by decide) (by decide) (by decide)).trans ((nr3 118 (by decide) (by decide) (by decide) (by decide)).trans r118_2))
      (h15_n 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans h108)
      (h15_n 109 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans h109)
      (fun j hj => ⟨(s4_nm_below _ (by omega)).trans (hinv.edge_tables j hj).2.1,
        (s4_nm_below _ (by omega)).trans (hinv.edge_tables j hj).2.2.1⟩)
      s4_ptrs s4_parents s4_zero
  let s5 := (arithmeticStep buildForestEntry)^[k5] a5
  have run5 : (arithmeticStep F)^[k5] (arithmeticAt 54 s4) = arithmeticAt 63 s5 := by
    have lay5 : placedArithBlock b5 buildForestEntry [] = F := by
      dsimp only [placedArithBlock]
      rw [hb5len]
      simp only [F, forestBuildArith, b5, b4, b3, List.append_nil, List.append_assoc]
    have pl5 := placed_arith_iterate b5 buildForestEntry [] k5 a5 hr5
    rw [lay5, hb5len] at pl5
    have hpc4 : s4.pc = 9 := pc4
    have init5 : arithmeticAt 63 a5 = arithmeticAt 54 s4 := by simp [a5, arithmeticAt, hpc4]
    rwa [init5] at pl5
  -- Combine all 5 stages
  let k := k5 + ((8 * G.length + 2) + ((7 * 2^d + 5) + ((6 * n + 10) + k1)))
  refine ⟨k, ?_, ?_⟩
  · dsimp only [k, d] at hk5 ⊢
    omega
  have h12 : (arithmeticStep F)^[(6 * n + 10) + k1] s = arithmeticAt 28 s2 := by
    rw [Function.iterate_add_apply, run1, run2]
  have h123 : (arithmeticStep F)^[(7 * 2^d + 5) + ((6 * n + 10) + k1)] s = arithmeticAt 43 s3 := by
    rw [Function.iterate_add_apply, h12, run3]
  have h1234 : (arithmeticStep F)^[(8 * G.length + 2) + ((7 * 2^d + 5) + ((6 * n + 10) + k1))] s =
      arithmeticAt 54 s4 := by
    rw [Function.iterate_add_apply, h123, run4]
  have hcomp : (arithmeticStep F)^[k] s = arithmeticAt 63 s5 := by
    change (arithmeticStep F)^[k5 + ((8 * G.length + 2) + ((7 * 2^d + 5) + ((6 * n + 10) + k1)))] s = _
    rw [Function.iterate_add_apply, h1234, run5]
  rw [hcomp]
  have hr5_all (r : ℕ) (h14 : r ≠ 14) (h16 : r ≠ 16) (h17 : r ≠ 17) (h18 : r ≠ 18) (h19 : r ≠ 19)
      (h70 : r < 70 ∨ 79 < r) (h113 : r ≠ 113) (h114 : r ≠ 114) (h117 : r ≠ 117) (h118 : r ≠ 118)
      (h120 : r ≠ 120) (h121 : r ≠ 121) (h122 : r ≠ 122) (h133 : r ≠ 133) (h134 : r ≠ 134)
      (h150 : r ≠ 150) (h153 : r ≠ 153) (h154 : r ≠ 154) (h155 : r ≠ 155) (h156 : r ≠ 156) (h157 : r ≠ 157) :
      s5.nr r = s.nr r :=
    (nr5 r (by omega) h150).trans (h15_n r h14 h16 h17 h18 h19 h70 h113 h114 h117 h118 h120 h121 h122 h133 h134 h150 h153 h154 h155 h156 h157)
  have hrr_pres (r : ℕ) (a60 : r ≠ 60) (a61 : r ≠ 61) (a70 : r ≠ 70) (a71 : r ≠ 71)
      (a140 : r ≠ 140) (a141 : r ≠ 141) (a143 : r ≠ 143) (a144 : r ≠ 144) :
      s5.rr r = s.rr r := by
    have t5 := rr5 r a70 a71
    have t4 := congrFun rr4 r
    have t3 := congrFun rr3 r
    have t2 := congrFun rr2 r
    have t1 := rr1 r a60 a61 a140 a141 a143 a144
    exact t5.trans (t4.trans (t3.trans (t2.trans t1)))
  have nm_below_arena (x : ℕ) (hx : x < arena) : s5.nm x = s4.nm x := (frames5 x (Or.inl hx)).1
  refine ⟨congrArg (63 + ·) pc5, hr5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hr5_all, ?_, ?_, ?_, ?_, hrr_pres, ?_, ?_, ?_, inv5, ?_, ?_⟩
  · exact (nr5 0 (by decide) (by decide)).trans ((nr4 0 (by decide) (by decide) (by decide)).trans
      ((nr3 0 (by decide) (by decide) (by decide) (by decide)).trans ((nr2 0 (by decide)).trans
      ((nr1 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz))))
  · exact (nr5 100 (by decide) (by decide)).trans ((nr4 100 (by decide) (by decide) (by decide)).trans
      ((nr3 100 (by decide) (by decide) (by decide) (by decide)).trans ((nr2 100 (by decide)).trans
      ((nr1 100 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hn))))
  · exact (nr5 111 (by decide) (by decide)).trans ((nr4 111 (by decide) (by decide) (by decide)).trans
      ((nr3 111 (by decide) (by decide) (by decide) (by decide)).trans ((nr2 111 (by decide)).trans
      ((nr1 111 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmreg))))
  · exact (nr5 112 (by decide) (by decide)).trans ((nr4 112 (by decide) (by decide) (by decide)).trans n112_3)
  · exact (nr5 113 (by decide) (by decide)).trans ((nr4 113 (by decide) (by decide) (by decide)).trans n113_3)
  · exact (nr5 114 (by decide) (by decide)).trans ((nr4 114 (by decide) (by decide) (by decide)).trans
      ((nr3 114 (by decide) (by decide) (by decide) (by decide)).trans ((nr2 114 (by decide)).trans n114_1)))
  · exact (nr5 117 (by decide) (by decide)).trans ((nr4 117 (by decide) (by decide) (by decide)).trans n117_3)
  · exact (nr5 118 (by decide) (by decide)).trans ((nr4 118 (by decide) (by decide) (by decide)).trans
      ((nr3 118 (by decide) (by decide) (by decide) (by decide)).trans r118_2))
  · exact (nr5 120 (by decide) (by decide)).trans ((nr4 120 (by decide) (by decide) (by decide)).trans
      ((nr3 120 (by decide) (by decide) (by decide) (by decide)).trans r120_2))
  · exact (nr5 121 (by decide) (by decide)).trans ((nr4 121 (by decide) (by decide) (by decide)).trans n121_3)
  · exact (nr5 122 (by decide) (by decide)).trans ((nr4 122 (by decide) (by decide) (by decide)).trans
      ((nr3 122 (by decide) (by decide) (by decide) (by decide)).trans r122_2))
  · exact (nr5 133 (by decide) (by decide)).trans ((nr4 133 (by decide) (by decide) (by decide)).trans n133_3)
  · exact (nr5 134 (by decide) (by decide)).trans ((nr4 134 (by decide) (by decide) (by decide)).trans
      ((nr3 134 (by decide) (by decide) (by decide) (by decide)).trans ((nr2 134 (by decide)).trans n134_1)))
  · exact (nr5 151 (by decide) (by decide)).trans ((nr4 151 (by decide) (by decide) (by decide)).trans
      ((nr3 151 (by decide) (by decide) (by decide) (by decide)).trans ((nr2 151 (by decide)).trans
      (nr1 151 (by decide) (by decide) (by decide) (by decide) (by decide)))))
  · exact (nr5 153 (by decide) (by decide)).trans ((nr4 153 (by decide) (by decide) (by decide)).trans
      ((nr3 153 (by decide) (by decide) (by decide) (by decide)).trans r153_2))
  · exact (nr5 156 (by decide) (by decide)).trans ((nr4 156 (by decide) (by decide) (by decide)).trans
      ((nr3 156 (by decide) (by decide) (by decide) (by decide)).trans r156_2))
  · exact (hrr_pres 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20
  · exact (hrr_pres 45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h45
  · exact (rr5 140 (by decide) (by decide)).trans ((congrFun rr4 140).trans ((congrFun rr3 140).trans ((congrFun rr2 140).trans r140_1)))
  · exact (rr5 141 (by decide) (by decide)).trans ((congrFun rr4 141).trans ((congrFun rr3 141).trans ((congrFun rr2 141).trans r141_1)))
  · intro j hj
    exact (nm_below_arena (table + j) (by dsimp [arena, links, dense, leaf]; omega)).trans (s4_ptrs j hj)
  · intro x hx
    have hx' : x < stride := calc
      x < 2^d * 2 := hx
      _ = stride := Nat.mul_comm (2^d) 2
    exact (nm_below_arena (links + x) (by dsimp only [arena]; omega)).trans (s4_parents x hx)
  · intro j hj
    have hjp : j < 2^d := hj.trans_le hlen_pow
    have hjm : j < m := hj.trans_le hm
    have h1lt : leaf + (2^d + j) < arena := by
      have hpow : 2^d + j < 2 * 2^d := by rw [two_mul]; exact Nat.add_lt_add_left hjp _
      have hlea : leaf + stride ≤ arena := by dsimp only [arena, links, dense]; omega
      dsimp only [stride] at hlea
      omega
    have h2lt : dense + j < arena := by
      have hm1 : dense + j < dense + m := Nat.add_lt_add_left hjm dense
      have hm2 : dense + m ≤ arena := by dsimp only [arena, links]; omega
      omega
    exact ⟨(nm_below_arena _ h1lt).trans (leaves4 j hj).1,
      (nm_below_arena _ h2lt).trans (leaves4 j hj).2⟩
  · intro j hj
    rcases hj with hj | hj
    · exact (nm_below_arena j (by dsimp [arena, links, dense, leaf]; omega)).trans (s4_nm_below j hj)
    · have hge : arena + n * (2^d * 2) ≤ j := by simpa [stride, Nat.mul_comm] using hj
      have f5 := (frames5 j (Or.inr hge)).1
      have f4 := nmframe4 j (Or.inr (by dsimp [arena, links, dense, leaf, stride] at hge ⊢; omega))
        (Or.inr (by dsimp [arena, links, dense, leaf, stride] at hge ⊢; omega))
      have f3 := nmframe3 j (Or.inr (by dsimp [arena, links, dense, leaf, stride] at hge ⊢; omega))
      have f2 := nmframe2 j (Or.inr (by dsimp [arena, links, dense, leaf, stride] at hge ⊢; omega))
      exact f5.trans (f4.trans (f3.trans (f2.trans (congrFun nm1 j))))
  · intro j hj
    have hj' : j < arena ∨ arena + n * (2^d * 2) ≤ j := by
      rcases hj with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [stride, Nat.mul_comm] using h)
    exact (frames5 j hj').2.trans (by rw [congrFun rm4 j, congrFun rm3 j, congrFun rm2 j, congrFun rm1 j])

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem degree_readOutput_eq_halves_mul {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {s : ArithmeticState}
    (hinv : SampledGraphInv b G H halves w s.nm s.rm) (v : Fin b.n) (weight : ℝ)
    (hw : ∀ idx ∈ H, w idx = weight) :
    ((halves v.val).length : ℝ) * weight = degree b.n (readOutput s) v := by
  rw [packed_sampled_degree b G H halves w s v weight hinv hw, hinv.deg_eq v.val v.isLt]

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem splitByFlag (f : ℕ → Bool) (l : List ℕ) :
    l.Perm (l.filter (fun i => !(f i)) ++ l.filter f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : f a
    · simpa [h] using ih.cons a
    · simpa [h] using (ih.cons a).trans
        (List.perm_middle (a := a) (l₁ := l.filter (fun i => !(f i))) (l₂ := l.filter f)).symm

/-- Each removed half-edge at the refreshed vertex accounts for one old edge,
and every selected edge increases the final size by one. -/
private theorem refresh_size_balance {b : SampledBases} {G : Graph} {H H' Hrem added : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm) (u : Fin b.n)
    (hnew : H'.Perm (Hrem ++ added))
    (hrem : Hrem.Perm (H.filter (fun i =>
      let e := G.getD i ⟨0,0,0,0⟩
      e.u ≠ u.val ∧ e.v ≠ u.val))) :
    H'.length + (halves u.val).length = H.length + added.length := by
  classical
  let f := fun i => decide ((G.getD i ⟨0,0,0,0⟩).u = u.val ∨ (G.getD i ⟨0,0,0,0⟩).v = u.val)
  have hfilter : H.filter (fun i => !(f i)) =
      H.filter (fun i => decide ((G.getD i ⟨0,0,0,0⟩).u ≠ u.val ∧ (G.getD i ⟨0,0,0,0⟩).v ≠ u.val)) := by
    simp [f]
  have hsplit := splitByFlag f H
  have hhalf := halves_after_refresh_length hinv u hsplit (hinv.nodupH.filter _)
    (fun i hi => by rw [hfilter] at hi; exact of_decide_eq_true (List.mem_filter.mp hi).2)
    (fun i hi => ⟨hinv.memG i (List.mem_filter.mp hi).1, of_decide_eq_true (List.mem_filter.mp hi).2⟩)
  have h1 := hsplit.length_eq
  have h2 := hnew.length_eq
  have h3 := hrem.length_eq
  simp only [List.length_append, hfilter] at h1 h2
  rw [h2, hhalf, h1, h3]
  ac_rfl

/-- Restrict the potential to edges incident to any vertex refreshed in the
prefix. This prevents the first update from being charged for the whole initial graph. -/
private theorem refresh_filtered_balance {b : SampledBases} {G : Graph} {H H' rem added : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm) (u : Fin b.n) (keep : ℕ → Bool)
    (hnew : H'.Perm (rem ++ added))
    (hrem : rem.Perm (H.filter (fun i =>
      let e := G.getD i ⟨0,0,0,0⟩
      e.u ≠ u.val ∧ e.v ≠ u.val)))
    (hkeep : ∀ i ∈ H, (G.getD i ⟨0,0,0,0⟩).u = u.val ∨ (G.getD i ⟨0,0,0,0⟩).v = u.val →
      keep i = true) :
    (H'.filter keep).length + (halves u.val).length ≤ (H.filter keep).length + added.length := by
  let outside := fun i => !(keep i)
  have hold : (H.filter outside).Perm (rem.filter outside) := by
    have hr := hrem.filter outside
    suffices H.filter outside = (H.filter (fun i =>
        let e := G.getD i ⟨0,0,0,0⟩
        decide (e.u ≠ u.val ∧ e.v ≠ u.val))).filter outside by
      rw [this]; exact hr.symm
    rw [List.filter_filter]
    apply List.filter_congr
    intro i hi
    by_cases h : keep i = true
    · simp [outside,h]
    · have hn := mt (hkeep i hi) h
      simp only [not_or] at hn
      simpa [outside,h] using hn
  have hout : (H.filter outside).length ≤ (H'.filter outside).length := by
    have h := (hnew.filter outside).length_eq
    rw [List.filter_append,List.length_append] at h
    rw [hold.length_eq, h]; omega
  have h1 := (splitByFlag keep H).length_eq
  have h2 := (splitByFlag keep H').length_eq
  have hb := refresh_size_balance hinv u hnew hrem
  dsimp only [outside] at hout
  simp only [List.length_append] at h1 h2
  omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

variable {e : CoupledInput}

private def PrefixWork.initial (M : ℕ) (a : e.Node) : PrefixWork M a a :=
  ⟨[],by simp,fun _ _ => by simp⟩

private def PrefixWork.push {M} {f a b : e.Node} (p : PrefixWork M f a) (ha : e.Aligned a)
    (r : e.RepairRecord a b) (hM : r.added.length ≤ M) : PrefixWork M f b := by
  refine ⟨r.vertex :: p.vertices,?_,?_⟩
  · rw [r.repairs,←p.count,List.length_cons]; omega
  intro U hu
  have prev := p.balance U (fun j hj => hu j (List.mem_cons_of_mem _ hj))
  have hpot := refresh_filtered_balance ha.inv.inv r.vertex (touches e U) r.newEdges r.removed
    (fun i _ h => List.any_eq_true.mpr ⟨r.vertex,hu _ (List.mem_cons_self),by simpa using h⟩)
  change potential b U + (a.halves r.vertex.val).length ≤ potential a U + r.added.length at hpot
  have hcost : b.s.work ≤ a.s.work + e.workFactor*(1+(a.halves r.vertex.val).length+r.added.length) := r.cost
  have hcharge : (1+(a.halves r.vertex.val).length+r.added.length) + potential b U ≤
      potential a U + (1+2*M) := by omega
  have hmul := Nat.mul_le_mul_left e.workFactor hcharge
  rw [Nat.mul_add e.workFactor (1+(a.halves r.vertex.val).length+r.added.length) (potential b U),
    Nat.mul_add e.workFactor (potential a U) (1+2*M)] at hmul
  rw [List.length_cons,Nat.add_mul,one_mul,Nat.mul_add,Nat.mul_add]
  rw [Nat.mul_add] at prev
  omega

private theorem filter_any_le_sum (H : List ℕ) (U : List (Fin e.n)) :
    (H.filter (touches e U)).length ≤
      (U.map fun u => (H.filter (touches e [u])).length).sum := by
  induction U with
  | nil => simp [touches]
  | cons u us ih =>
    have hle : (H.filter (touches e (u::us))).length ≤
        (H.filter (touches e [u])).length + (H.filter (touches e us)).length := by
      clear ih
      induction H with
      | nil => simp
      | cons j js ih =>
        have he : touches e (u::us) j = (touches e [u] j || touches e us j) := by simp [touches]
        cases h : touches e [u] j <;> cases ht : touches e us j <;>
          simp [List.filter_cons,he,h,ht] <;> omega
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem potential_bound (a : e.Node) (ha : e.Aligned a) (U : List (Fin e.n)) (M : ℕ)
    (hM : ∀ v : Fin e.n, (a.halves v.val).length ≤ M) : potential a U ≤ U.length*M := by
  have hs (u : Fin e.n) : (a.H.filter (touches e [u])).length ≤ M := by
    let keep := touches e [u]
    let rest := a.H.filter fun j => !(keep j)
    have split := splitByFlag keep a.H
    have perm : rest.Perm (a.H.filter fun j =>
        let z := e.G.getD j ⟨0,0,0,0⟩
        z.u ≠ u.val ∧ z.v ≠ u.val) := by simp [rest,keep,touches]
    have h := refresh_size_balance ha.inv.inv u (H' := a.H) (Hrem := rest)
      (added := a.H.filter keep) split perm
    exact (by omega : (a.H.filter keep).length ≤ (a.halves u.val).length).trans (hM u)
  refine (filter_any_le_sum a.H U).trans ?_
  induction U with
  | nil => simp
  | cons u us ih => simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul, Nat.add_comm M] using
      Nat.add_le_add (hs u) ih

private theorem PrefixWork.total {M} {f a : e.Node} (p : PrefixWork M f a) (hf : e.Aligned f)
    (hmax : ∀ v : Fin e.n, (f.halves v.val).length ≤ M) :
    a.s.work ≤ f.s.work + e.workFactor*(p.vertices.length*(1+3*M)) := by
  have h := p.balance p.vertices (fun _ hv => hv)
  have hv := potential_bound f hf p.vertices M hmax
  have hh := Nat.mul_le_mul_left e.workFactor (Nat.add_le_add_right hv (p.vertices.length*(1+2*M)))
  rw [show p.vertices.length*M+p.vertices.length*(1+2*M)=p.vertices.length*(1+3*M) by ring] at hh
  omega

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

private theorem RunPath.aligned {e : CoupledInput} {f a : e.Node} (p : RunPath f a) : e.Aligned a := by
  cases p <;> assumption

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

variable {e : CoupledInput} {f a : e.Node}

private theorem RunPath.prefixWork (p : RunPath f a) {M} (bound : SamplerBound e M) :
    Nonempty (PrefixWork M f a) := by
  induction p with
  | initial => exact ⟨.initial M f⟩
  | quiet prev _ r _ ih | emit prev _ _ _ r _ ih =>
    obtain ⟨w⟩ := ih
    exact ⟨w.push prev.aligned r (bound prev.aligned r)⟩

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

private theorem work_allowance (e : CoupledInput) (c : ℝ) (hη : 0 < e.η) (hu : e.η ≤ 1/2)
    (hd : 0 < e.Δ) :
    let M := sampleLimit e.K e.m e.η e.Δ c
    (((20*e.workFactor*(1+3*M) : ℕ) : ℝ)) ≤
      (sampledTransferBounds e.K c).updateConstant * logCapacity e.m ^ 6 * e.η⁻¹ ^ 4 := by
  intro M
  let L := logCapacity e.m
  let E := e.η⁻¹
  let D : ℝ := (e.K : ℝ) + ⌈c⌉₊ + 10
  have hL : 1 ≤ L := by
    change 1 ≤ 1 + Real.log (max 2 e.m : ℕ)
    have hm : 1 ≤ max 2 e.m := by omega
    linarith [Real.log_nonneg (show (1:ℝ) ≤ (max 2 e.m : ℕ) by exact_mod_cast hm)]
  have hE : 1 ≤ E := by
    dsimp [E]; rw [inv_eq_one_div]; apply (le_div_iff₀ hη).2; linarith
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) e.K,Nat.cast_nonneg (α:=ℝ) ⌈c⌉₊]
  have hl : 0 ≤ L := by linarith
  have he : 0 ≤ E := by linarith
  have hp : 1 ≤ D * L^3 * E^2 := by
    calc
      1 = (1:ℝ)*1^3*1^2 := by norm_num
      _ ≤ _ := by gcongr
  have hs := budget_sampling_work_bound e.m e.K (⌈c⌉₊+8) e.η e.Δ hη hu hd
  change (((18+18*(e.m.log2+1))*M : ℕ):ℝ) ≤ _ at hs
  push_cast at hs
  have hm0 : (0:ℝ) ≤ M := by positivity
  have h18 : 18*(M:ℝ) ≤ _ := mul_le_mul_of_nonneg_right
    (show (18:ℝ) ≤ 18+18*((e.m.log2:ℝ)+1) by linarith [Nat.cast_nonneg (α:=ℝ) e.m.log2]) hm0
  have hM : (M:ℝ) ≤ 500000*D*L^3*E^2 := by
    have hcoeff : (108*(80000*(e.K:ℝ)+2*((⌈c⌉₊:ℝ)+8)+1)) ≤ 18*(500000*D) := by
      dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) e.K,Nat.cast_nonneg (α:=ℝ) ⌈c⌉₊]
    have hprod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ L^3)) (by positivity : 0 ≤ E^2)
    linarith only [h18.trans hs,hprod]
  have hscore : 1+3*(M:ℝ) ≤ 1500001*D*L^3*E^2 := by linarith only [hp,hM]
  have hlog : ((max 2 e.m).log2:ℝ)+3 ≤ 4*L := by linarith [capacity_bits_le_log e.m]
  have hA : (e.workFactor : ℝ) ≤ 16000*L^2 := by
    unfold workFactor; push_cast
    calc
      _ ≤ 1000*(4*L)^2 := by gcongr
      _ = _ := by ring
  push_cast
  change 20*(e.workFactor:ℝ)*(1+3*(M:ℝ)) ≤ 10^12*D*L^6*E^4
  calc
    _ ≤ 20*(16000*L^2)*(1500001*D*L^3*E^2) := by gcongr
    _ = 480000320000*D*(L^5*1)*(E^2*1^2) := by ring
    _ ≤ (10:ℝ)^12*D*(L^5*L)*(E^2*E^2) := by gcongr <;> norm_num
    _ = _ := by ring

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

variable {e : CoupledInput}

private theorem Valid.degree_pos (v : e.Valid) : 0 < e.Δ :=
  initialMaxDegree_pos v.graph v.weights v.dense

private theorem Valid.rate_pos (v : e.Valid) : 0 < e.p := by
  have h : 1-e.p < 1 := v.qsmall
  linarith

private theorem YieldInfo.bound {a : e.Node} {o : Snapshot} (hy : YieldInfo a o)
    (v : e.Valid) (hu : e.η ≤ 1/2) (ha : e.Aligned a) (c : ℝ) :
    ReweightedSubgraph e.n o.G o.H ∧
    (o.H.length : ℝ) ≤ sizeBudget (sampledTransferBounds e.K c) e.n e.m e.η ∧
    ∀ u : Fin e.n, (a.halves u.val).length ≤ sampleLimit e.K e.m e.η e.Δ c := by
  have hp := v.rate_pos
  have hd := v.degree_pos
  have hperm := ha.alignedFields.sampled
  refine ⟨?_,?_,?_⟩
  · rw [hy.live, hy.sampled, ←ha.inv.ro_eq]
    exact ha.inv.inv.reweighted_readOutput ha.liveEdges (fun i hi => by
      rw [ha.inv.weights i hi]; exact (inv_pos.mpr hp).le)
  · rw [hy.sampled,hperm.length_eq]
    exact budget_completed_sizeBudget e.K e.n e.m _ e.G e.η e.T v.graph v.weights hu hd hp
      e.strategy e.raw a.index hy.complete rfl rfl rfl
  intro u
  have he := degree_readOutput_eq_halves_mul ha.inv.inv u e.p⁻¹ ha.inv.weights
  rw [ha.inv.ro_eq] at he
  have hpairs : pairWeights e.n a.model.H = pairWeights e.n a.r.H := by
    funext i j; exact (hperm.map _).sum_eq
  have hdeg : degree e.n a.model.H u = degree e.n a.r.H u := by simp only [degree,hpairs]
  change ((a.halves u.val).length : ℝ)*e.p⁻¹ = degree e.n a.model.H u at he
  rw [hdeg] at he
  have hlive := degree_of_live_supported_le_initial e.n e.G a.r.live u v.graph v.weights
    (BudgetReplay.refreshRun_live_deletion_bounds e.K e.m e.n e.G e.η e.T e.strategy e.raw a.index).1
  have herr := (le_abs_self _).trans (BudgetAnalysis.completed_degree_error a.r e.η e.Δ hy.complete u)
  have hsmall : degree e.n a.r.H u ≤ 2*e.Δ := by
    change degree e.n a.r.live u ≤ e.Δ at hlive
    nlinarith [mul_le_mul_of_nonneg_right hu hd.le]
  have hh := mul_le_mul_of_nonneg_right (he.le.trans hsmall) hp.le
  rw [mul_assoc,inv_mul_cancel₀ hp.ne',mul_one] at hh
  have hr : ((a.halves u.val).length : ℝ) ≤ 2*e.p*e.Δ := by linarith
  have hn : (a.halves u.val).length ≤ ⌈2*e.p*e.Δ⌉₊ := by exact_mod_cast hr.trans (Nat.le_ceil _)
  exact hn.trans (Nat.le_add_right _ _)

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

section

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

variable {e : CoupledInput} {f a : e.Node} {o : Snapshot}

private theorem budget_of_charge (v : e.Valid) (hu : e.η ≤ 1/2) (c : ℝ) (z t : ℕ)
    (h : z ≤ t*(20*e.workFactor*(1+3*sampleLimit e.K e.m e.η e.Δ c))) :
    (z:ℝ) ≤ (sampledTransferBounds e.K c).updateConstant*t*logCapacity e.m^6*e.η⁻¹^4 := by
  have hcast : (z:ℝ) ≤ (t:ℝ)*((20*e.workFactor*(1+3*sampleLimit e.K e.m e.η e.Δ c):ℕ):ℝ) := by exact_mod_cast h
  exact hcast.trans ((mul_le_mul_of_nonneg_left (work_allowance e c v.ηpos hu v.degree_pos) (Nat.cast_nonneg t)).trans_eq (by ring))

private theorem factor_pos : 9 ≤ e.workFactor := by
  unfold workFactor
  have h : 0 < ((max 2 e.m).log2+3)^2 := by positivity
  omega

private theorem initial_output_work (v : e.Valid) (hu : e.η ≤ 1/2) (c : ℝ) (hf : e.Aligned f)
    (init : f.s.work ≤ 10000*(e.n+e.m+1)*((max 2 e.m).log2+3)^2) (zero : f.r.refreshes=0)
    (bound : SamplerBound e (sampleLimit e.K e.m e.η e.Δ c))
    (p : RunPath f a) (hy : YieldInfo a o) (count : a.r.refreshes ≤ 3) :
    (o.work:ℝ) ≤ initBudget (sampledTransferBounds e.K c) e.n e.m e.η := by
  let M := sampleLimit e.K e.m e.η e.Δ c
  obtain ⟨w⟩ := p.prefixWork bound
  have hcount := w.count
  have hn : w.vertices.length ≤ 3 := by omega
  have hh : f.H.length ≤ e.m := (hf.inv.inv.nodupH.subperm (l₂:=List.range e.G.length)
    (fun i hi => List.mem_range.mpr (hf.inv.inv.memG i hi))).length_le.trans (by simpa using v.capacity)
  have hpot : potential f w.vertices ≤ e.m := (List.length_filter_le _ _).trans hh
  have hw := w.balance w.vertices (fun _ h => h)
  have hinit : f.s.work ≤ 10*(e.n+e.m+1)*e.workFactor := by
    exact init.trans_eq (by unfold workFactor; ring)
  have hb : o.work ≤ 10*(e.n+e.m+1)*e.workFactor + e.workFactor*(e.m+3*(1+2*M))+9 := by
    have hm := Nat.mul_le_mul_left e.workFactor (Nat.add_le_add hpot (Nat.mul_le_mul_right (1+2*M) hn))
    have hy' := hy.upper
    dsimp only [M] at hm ⊢
    omega
  have hA : 9 ≤ e.workFactor := factor_pos
  have h9 : 9 ≤ 9*e.workFactor := by omega
  have h := budget_of_charge v hu c o.work (e.n+e.m+1) (hb.trans (by
    change _ ≤ (e.n+e.m+1)*(20*e.workFactor*(1+3*M))
    ring_nf at *; omega))
  simpa [initBudget,sampledTransferBounds] using h

private theorem updated_output_work (v : e.Valid) (hu : e.η ≤ 1/2) (c : ℝ)
    (bound : SamplerBound e (sampleLimit e.K e.m e.η e.Δ c))
    {first : Snapshot} (hf : e.Aligned f) (hfirst : YieldInfo f first)
    (p : RunPath f a) (hy : YieldInfo a o) (j : ℕ) (count : a.r.refreshes ≤ 2*j+3) :
    (o.work:ℝ)-first.work ≤ updateBudget (sampledTransferBounds e.K c) e.m j e.η := by
  let M := sampleLimit e.K e.m e.η e.Δ c
  obtain ⟨w⟩ := p.prefixWork bound
  have hc := w.count
  have hn : w.vertices.length ≤ 3*(j+1) := by omega
  have ht := w.total hf (hfirst.bound v hu hf c).2.2
  have hlim := Nat.mul_le_mul_left e.workFactor (Nat.mul_le_mul_right (1+3*M) hn)
  have hA : 9 ≤ e.workFactor := factor_pos
  have h9 : 9 ≤ 9*e.workFactor := by omega
  have ho := hy.upper
  have hf' := hfirst.lower
  have hcst : o.work ≤ first.work + (j+1)*(20*e.workFactor*(1+3*M)) := by
    change a.s.work ≤ f.s.work + e.workFactor*(w.vertices.length*(1+3*M)) at ht
    ring_nf at ht hlim ⊢; omega
  have hb := budget_of_charge v hu c ((j+1)*(20*e.workFactor*(1+3*M))) (j+1) le_rfl
  have hcast : (o.work:ℝ) ≤ (first.work:ℝ)+(((j+1)*(20*e.workFactor*(1+3*M)):ℕ):ℝ) := by exact_mod_cast hcst
  rw [updateBudget]
  change (o.work:ℝ)-first.work ≤ (sampledTransferBounds e.K c).updateConstant*((j:ℝ)+1)*logCapacity e.m^6*e.η⁻¹^4
  push_cast at hb hcast
  linarith

end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

end

set_option maxHeartbeats 3000000 in
theorem solution : (type_of% (@AdaptiveRefresh.Main.RAMImplementation.BudgetReplay.refreshRun_live_deletion_bounds)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.CoupledInput.YieldInfo.bound)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.CoupledInput.initial_output_work)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.CoupledInput.updated_output_work)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.forestBuildArith_correct)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.removeIncident_to_exit93)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.repairChoiceCode_correct)) :=
  ⟨@AdaptiveRefresh.Main.RAMImplementation.BudgetReplay.refreshRun_live_deletion_bounds,
    @AdaptiveRefresh.Main.RAMImplementation.CoupledInput.YieldInfo.bound,
    @AdaptiveRefresh.Main.RAMImplementation.CoupledInput.initial_output_work,
    @AdaptiveRefresh.Main.RAMImplementation.CoupledInput.updated_output_work,
    @AdaptiveRefresh.Main.RAMImplementation.forestBuildArith_correct,
    @AdaptiveRefresh.Main.RAMImplementation.removeIncident_to_exit93,
    @AdaptiveRefresh.Main.RAMImplementation.repairChoiceCode_correct⟩


