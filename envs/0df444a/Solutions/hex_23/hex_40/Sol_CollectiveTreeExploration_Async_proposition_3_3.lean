-- Prove2me | solution 1 for CollectiveTreeExploration.Async.proposition_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:58.957275+00:00
-- url     : https://prove2.me/submissions/727907f8-6768-441a-8031-88fba13a04a4

import Mathlib
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy
import Theorems.hex_c8.hex_57.Thm_CollectiveTreeExploration_Async_Aux_play_invariants
import Theorems.hex_db.hex_6d.Thm_CollectiveTreeExploration_Async_Aux_elong_bound
import Theorems.hex_90.hex_a5.Thm_CollectiveTreeExploration_Async_Aux_fork_bound
import Theorems.hex_12.hex_fb.Thm_CollectiveTreeExploration_Async_Aux_deletion_bound
import Theorems.hex_59.hex_47.Thm_CollectiveTreeExploration_Async_Aux_fracMin_static

open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async

namespace P33Aux

noncomputable def phiOf (k : ℕ) (st : GState) : ℝ := st.tree.Phi k (st.tree.fracMin k)

noncomputable def finalFrom (st : GState) (recs : List StepRecord) : GState :=
  match recs.getLast? with
  | some r => r.after
  | none => st

lemma finalFrom_cons (st : GState) (r : StepRecord) (recs : List StepRecord) :
    finalFrom st (r :: recs) = finalFrom r.after recs := by
  cases recs with
  | nil => simp [finalFrom]
  | cons a l =>
    simp only [finalFrom, List.getLast?_cons_cons]
    rw [List.getLast?_cons]

lemma run_mem_step {k : ℕ} (S : CTMStrategy k) :
    ∀ (es past : List Event) (st : GState) (recs : List StepRecord),
      ctmRunFrom S past es st = some recs →
      ∀ r ∈ recs, ∃ past', ctmStep S past' r.before r.event = some (r.after, r.cost) := by
  intro es
  induction es with
  | nil => intro past st recs h; simp [ctmRunFrom] at h; subst h; simp
  | cons e es ih =>
    intro past st recs h
    simp only [ctmRunFrom] at h
    split at h
    · simp at h
    · rename_i st' c hstep
      obtain ⟨recs', h', rfl⟩ := Option.map_eq_some_iff.mp h
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨past, hstep⟩
      · exact ih _ _ _ h' r hr

lemma run_telescope {k : ℕ} (S : CTMStrategy k) (K : ℝ) (hK : 0 ≤ K) :
    ∀ (es past : List Event) (st : GState) (recs : List StepRecord),
      ctmRunFrom S past es st = some recs →
      (∀ r ∈ recs, fracStepCost k r ≤ ENNReal.ofReal (K * (phiOf k r.after - phiOf k r.before)) ∧
        phiOf k r.before ≤ phiOf k r.after) →
      fracCost k recs ≤ ENNReal.ofReal (K * (phiOf k (finalFrom st recs) - phiOf k st)) ∧
        phiOf k st ≤ phiOf k (finalFrom st recs) := by
  intro es
  induction es with
  | nil =>
    intro past st recs h _; simp [ctmRunFrom] at h; subst h
    simp [fracCost, finalFrom]
  | cons e es ih =>
    intro past st recs h hP
    simp only [ctmRunFrom] at h
    split at h
    · simp at h
    · rename_i st' c hstep
      obtain ⟨recs', h', rfl⟩ := Option.map_eq_some_iff.mp h
      have hP' : ∀ r ∈ recs', _ := fun r hr => hP r (List.mem_cons_of_mem _ hr)
      obtain ⟨ih1, ih2⟩ := ih _ _ _ h' hP'
      obtain ⟨h01, h02⟩ := hP ⟨st, e, st', c⟩ (List.mem_cons_self ..)
      simp only at h01 h02
      rw [finalFrom_cons]
      simp only
      refine ⟨?_, le_trans h02 ih2⟩
      have hsum : fracCost k (⟨st, e, st', c⟩ :: recs') =
          fracStepCost k ⟨st, e, st', c⟩ + fracCost k recs' := by
        simp [fracCost]
      rw [hsum]
      calc fracStepCost k ⟨st, e, st', c⟩ + fracCost k recs'
          ≤ ENNReal.ofReal (K * (phiOf k st' - phiOf k st)) +
            ENNReal.ofReal (K * (phiOf k (finalFrom st' recs') - phiOf k st')) := add_le_add h01 ih1
        _ = ENNReal.ofReal (K * (phiOf k (finalFrom st' recs') - phiOf k st)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hK (by linarith)) (mul_nonneg hK (by linarith))]
          congr 1; ring


lemma len_pos_of_game {T : WTree} (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (hr : u ≠ T.root) :
    0 < T.len u := by
  obtain ⟨B, hB1, hB2, hB3⟩ := hT.positiveTree
  have hne : (⟨u, hu⟩ : {v // v ∈ T.V}) ≠ B.root := by
    intro h; apply hr; rw [← hB1, ← h]
  have := B.W_pos ⟨u, hu⟩ hne
  rwa [hB3 ⟨u, hu⟩ hr] at this

lemma elongAt_game {T : WTree} (hT : T.IsGameTree) (l : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (T.elongAt l s).IsGameTree := by
  obtain ⟨B, hB1, hB2, hB3⟩ := hT.positiveTree
  let W' : {v // v ∈ T.V} → ℝ := fun v => B.W v + (if v.val = l then s else 0)
  have hW' : ∀ v, v ≠ B.root → 0 < W' v := by
    intro v hv
    have := B.W_pos v hv
    simp only [W']
    split_ifs <;> linarith
  let B' : PolylogKServer.HST.WTree {v // v ∈ T.V} :=
    ⟨B.root, B.parent, B.depth, B.parent_root, B.depth_root, B.depth_parent, W', hW'⟩
  refine ⟨⟨B', hB1, hB2, ?_⟩, hT.branching⟩
  intro v hv
  have h3 := hB3 v hv
  show W' v = Function.update T.len l (T.len l + s) v.val
  by_cases h : v.val = l
  · simp only [W', if_pos h]; rw [h, Function.update_self, ← h, h3]
  · simp only [W', if_neg h]; rw [Function.update_of_ne h, h3, add_zero]

lemma phi_elong_ge (T : WTree) (k : ℕ) (l : ℕ) (s : ℝ) (hs : 0 ≤ s) (y : ℕ → ℝ)
    (hy : ∀ v, 0 ≤ y v) : T.Phi k y ≤ (T.elongAt l s).Phi k y := by
  unfold WTree.Phi
  apply Finset.sum_le_sum
  intro u _
  have hm : 0 ≤ T.mass y u := Finset.sum_nonneg (fun v _ => hy v)
  have hp : 0 ≤ (T.mass y u) ^ (pexp k) := Real.rpow_nonneg hm _
  show T.len u * T.mass y u ^ pexp k ≤ Function.update T.len l (T.len l + s) u * T.mass y u ^ pexp k
  apply mul_le_mul_of_nonneg_right _ hp
  by_cases h : u = l
  · subst h; rw [Function.update_self]; linarith
  · rw [Function.update_of_ne h]

lemma OT_nonneg (T : WTree) (y y' : ℕ → ℝ) (h : ∀ u ∈ T.V.erase T.root, 0 ≤ T.len u) :
    0 ≤ T.OT y y' :=
  Finset.sum_nonneg (fun u hu => mul_nonneg (h u hu) (abs_nonneg _))

end P33Aux

namespace P33Aux

lemma step_bound (k : ℕ) (hk : 2 ≤ k) (K : ℝ) (hKdef : K = 32 * Real.log (2 * (k : ℝ)) / eps k)
    (hK : 0 < K) (r : StepRecord) (past : List Event)
    (hstep : ctmStep (powerStrategy k) past r.before r.event = some (r.after, r.cost))
    (hT : r.before.tree.IsGameTree)
    (hy0 : ∀ ℓ ∈ r.before.tree.leaves, (1 / 2 : ℝ) ≤ r.before.tree.fracMin k ℓ)
    (hel : ∀ l τ, r.event = Event.elong l τ →
        ∀ s ∈ Set.Ico 0 τ, (1 / 2 : ℝ) ≤ (r.before.tree.elongAt l s).fracMin k l)
    (hfk : ∀ l m, r.event = Event.fork l m →
        0 < r.before.tree.forkLength k l m r.before.x ∧ r.before.tree.forkLength k l m r.before.x ≤ 1 ∧
        ∀ s ∈ Set.Ioc (0 : ℝ) (r.before.tree.forkLength k l m r.before.x),
          ∀ ℓ ∈ (r.before.tree.fork l m s).leaves,
            (1 / 2 : ℝ) ≤ (r.before.tree.fork l m s).fracMin k ℓ) :
    fracStepCost k r ≤ ENNReal.ofReal (K * (phiOf k r.after - phiOf k r.before)) ∧
      phiOf k r.before ≤ phiOf k r.after := by
  obtain ⟨st, e, st', c⟩ := r
  simp only at hstep hT hy0 hel hfk ⊢
  cases e with
  | elong l τ =>
    have hel' := hel l τ rfl
    simp only [ctmStep] at hstep
    split at hstep
    swap
    · simp at hstep
    rename_i hc
    obtain ⟨⟨hl, hlr, _⟩, hτ, _⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, -⟩ := hstep
    have hb := Aux.elong_bound k hk st.tree hT l hl hlr τ hτ hy0 hel'
    rw [← hKdef] at hb
    refine ⟨hb, ?_⟩
    simp only [phiOf]
    have hG := elongAt_game hT l τ hτ
    have hs1 := Aux.fracMin_static k hk st.tree hT
    have hs2 := Aux.fracMin_static k hk (st.tree.elongAt l τ) hG
    have hcfg : st.tree.IsFracConfig k ((st.tree.elongAt l τ).fracMin k) := hs2.1.1
    calc st.tree.Phi k (st.tree.fracMin k) ≤ st.tree.Phi k ((st.tree.elongAt l τ).fracMin k) :=
          hs1.1.2 _ hcfg
      _ ≤ (st.tree.elongAt l τ).Phi k ((st.tree.elongAt l τ).fracMin k) :=
          phi_elong_ge _ _ _ _ hτ _ hcfg.2.1
  | fork l m =>
    obtain ⟨hδ0, hδ1, hδs⟩ := hfk l m rfl
    simp only [ctmStep, powerStrategy] at hstep
    split at hstep
    swap
    · simp at hstep
    rename_i hc
    obtain ⟨hl, _, hm, _⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, -⟩ := hstep
    have hb := Aux.fork_bound k hk st.tree hT l m hl hm _ hδ0 hδ1 hy0 hδs
    rw [← hKdef] at hb
    have hOT : 0 ≤ (st.tree.fork l m (st.tree.forkLength k l m st.x)).OT (st.tree.fracMin k)
        ((st.tree.fork l m (st.tree.forkLength k l m st.x)).fracMin k) := by
      apply OT_nonneg
      intro u hu
      rcases Finset.mem_erase.mp hu with ⟨hur, huV⟩
      simp only [WTree.fork] at hur huV ⊢
      split_ifs with hf
      · exact hδ0.le
      · rcases Finset.mem_union.mp huV with huV | huV
        · exact (len_pos_of_game hT huV hur).le
        · exfalso; apply hf
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huV
          exact ⟨by omega, by simp at hi; omega⟩
    have hΔ : 0 ≤ phiOf k ⟨st.tree.fork l m (st.tree.forkLength k l m st.x),
        responseEnd st.x [st.tree.forkSplit l m st.x]⟩ - phiOf k st := by
      have := hOT.trans hb
      exact nonneg_of_mul_nonneg_right (by simpa [phiOf] using this) hK
    refine ⟨?_, by linarith⟩
    simp only [fracStepCost]
    exact ENNReal.ofReal_le_ofReal (by simpa [phiOf] using hb)
  | del l =>
    simp only [ctmStep, powerStrategy] at hstep
    split at hstep
    swap
    · simp at hstep
    rename_i hc
    obtain ⟨hl, hlr, hsurv⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, -⟩ := hstep
    have hb := Aux.deletion_bound k hk st.tree hT l hl hlr hsurv hy0
    rw [← hKdef] at hb
    have hOT : 0 ≤ st.tree.OT (st.tree.fracMin k) ((st.tree.delete l).fracMin k) := by
      apply OT_nonneg
      intro u hu
      rcases Finset.mem_erase.mp hu with ⟨hur, huV⟩
      exact (len_pos_of_game hT huV hur).le
    have hΔ := nonneg_of_mul_nonneg_right (hOT.trans hb) hK
    refine ⟨?_, by simp only [phiOf]; linarith⟩
    simp only [fracStepCost]
    exact ENNReal.ofReal_le_ofReal (by simpa [phiOf] using hb)

end P33Aux

open P33Aux in
theorem solution (k : ℕ) (hk : 2 ≤ k) (es : List Event) (recs : List StepRecord)
    (h : ctmRun (powerStrategy k) es = some recs) :
    fracCost k recs ≤ ENNReal.ofReal (32 * Real.log (2 * (k : ℝ)) / eps k *
      (finalState k recs).tree.Phi k ((finalState k recs).tree.fracMin k)) := by
  have hk1 : (1 : ℝ) < 2 * (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hK : 0 < 32 * Real.log (2 * (k : ℝ)) / eps k := by
    have h1 : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos hk1
    have h2 : 0 < eps k := div_pos (Real.log_pos (by norm_num)) h1
    positivity
  have hinv := Aux.play_invariants k hk es recs h
  have hmem := run_mem_step (powerStrategy k) es [] (initState k) recs h
  have := run_telescope (powerStrategy k) _ hK.le es [] (initState k) recs h (fun r hr => by
    obtain ⟨past', hstep⟩ := hmem r hr
    obtain ⟨hT, hy0, hel, hfk⟩ := hinv r hr
    exact step_bound k hk _ rfl hK r past' hstep hT hy0 hel hfk)
  have hφ0 : phiOf k (initState k) = 0 := by
    simp [phiOf, initState, WTree.Phi]
  have hfin : finalFrom (initState k) recs = finalState k recs := rfl
  rw [hfin, hφ0, sub_zero] at this
  exact this.1
