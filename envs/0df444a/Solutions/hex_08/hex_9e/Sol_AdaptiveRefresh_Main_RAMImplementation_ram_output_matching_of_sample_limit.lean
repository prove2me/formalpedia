-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_output_matching_of_sample_limit
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-12T00:01:34.145472+00:00
-- url     : https://prove2.me/submissions/9efd50a8-8309-4a4f-8004-a0694d370d63

import Theorems.hex_c1.hex_39.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_09

open MeasureTheory

private theorem AdaptiveRefresh.Main.RAMImplementation.CoupledInput.matched_outputs : type_of% (@AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_09) := @AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_09

namespace AdaptiveRefresh.Main.RAMImplementation.CoupledInput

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



theorem Aligned.before_horizon {e} {a : Node e} (h : e.Aligned a) (hs : (e.actual e.horizon).stopped = true) :
    a.index < e.horizon := by
  by_contra! hl
  have he := refreshRun_eq_of_stopped e.K e.m e.n e.G e.η e.T e.strategy e.raw _ _ hl hs
  have hfalse := h.active
  change (e.actual a.index).stopped = false at hfalse
  rw [show e.actual a.index = e.actual e.horizon from he, hs] at hfalse
  contradiction

theorem Aligned.draws_le_index {e} {a : Node e} (h : e.Aligned a) : a.draws ≤ a.index := by
  rw [← h.cursor]
  exact (referenceCursor_strict e.q e.mode (fun xs y => xs++[y]) [] e.raw).id_le _



end AdaptiveRefresh.Main.RAMImplementation.CoupledInput

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem solution (K n m T : ℕ) (η c : ℝ) (G : Graph) (S : Strategy)
    (hK : 1 ≤ K) (hη : 0 < η) (hu : η < 1/2) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ z ∈ G, z.weight = 1) (dense : n < G.length)
    (sampled : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1) (ω : ℕ → ℝ) :
    let Δ := initialMaxDegree n G
    let q := 1-budgetSamplingRate K m η Δ
    let F := replayTape K n m T η q G S
    let S' := replayAdversary K n m T η q G S
    0 < q → q < 1 → (∀ i, ω i ∈ Set.Ico (0:ℝ) 1) → (∀ i, F ω i ∈ Set.Ico (0:ℝ) 1) →
    (∀ start ≤ 8*(G.length+1)^2, ∀ len ≤ ⌊Δ⌋₊,
      (gapSelect q (F ω) start 0 len).length <
        ⌈2*(1-q)*(⌊Δ⌋₊:ℕ)⌉₊ + (⌈c⌉₊+8)*((max 2 m).log2+1)) →
    ω ∈ budgetReferenceGood K n m T η G S' (fun _ _ => True) →
    SampledExecutionMatches K n m T η G S S' (sampledTransferBounds K c) (F ω) ω := by
  dsimp only
  intro hq hq' hraw hram limit good
  let e : CoupledInput := ⟨K,n,m,T,η,G,S,ω⟩
  have v : e.Valid := ⟨hK,hg,hm,hw,hη,dense,sampled,hq,hq',hraw,hram⟩
  rcases good with hempty | eqRate | ⟨hs,all⟩
  · cases G <;> simp_all
  · exact (sampled eqRate).elim
  apply e.matched_outputs v hu.le c _ hs (fun i => (all i).1)
  intro x y hx r
  have ix := hx.before_horizon hs
  have dr := hx.draws_le_index
  have lecap : r.blockLength ≤ ⌊e.Δ⌋₊ := Nat.le_floor r.length_le
  have b := limit (x.draws+1) (by change x.draws+1 ≤ e.horizon; omega) r.blockLength lecap
  rw [r.sampled]
  apply b.le.trans
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  change 2*(1-e.q)*(⌊e.Δ⌋₊:ℕ) ≤ 2*e.p*e.Δ
  have eq : 1-e.q = e.p := by change 1-(1-e.p) = e.p; ring
  rw [eq]
  have hp : 0 ≤ e.p := by have hh := v.qpos; have hh' := v.qsmall; change 1-e.p < 1 at hh'; linarith
  exact mul_le_mul_of_nonneg_left (Nat.floor_le ((Nat.cast_nonneg r.blockLength).trans r.length_le)) (by positivity)



