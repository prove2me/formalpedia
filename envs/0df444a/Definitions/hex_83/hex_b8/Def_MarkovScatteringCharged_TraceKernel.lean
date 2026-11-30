-- Prove2me | Definitions.hex_83.hex_b8.Def_MarkovScatteringCharged_TraceKernel
-- name    : MarkovScatteringCharged_TraceKernel
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:49:38.583247+00:00
-- url     : https://prove2.me/theorems/83b8d304-2236-5c4f-87c8-d1e1362bb1db
-- title:
--   Shared-site coefficient context · TraceKernel
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/TraceKernel.lean

import Definitions.hex_b9.hex_09.Def_MarkovScatteringCharged_FiniteReturn

/-!
# First-hit traces of finite chains

The hidden-state hitting law is obtained by successive finite-horizon probabilities,
starting at time zero. A step of the trace takes one ordinary step and then uses
this law to find the next visible state. No stationary distribution is used in the
definition of the hitting probabilities.
-/

namespace MarkovScattering.FiniteReturn

open Filter Topology

/-- A finite chain with positive stationary weights and a root reachable from every state. -/
structure RootedChain (Ω : Type*) [Fintype Ω] where
  P : Ω → Ω → ℝ
  mass : Ω → ℝ
  root : Ω
  nonneg : ∀ x y, 0 ≤ P x y
  rowSum : ∀ x, ∑ y, P x y = 1
  positive : ∀ x, 0 < mass x
  stationary : ∀ y, ∑ x, mass x * P x y = mass y
  toRoot : ∀ x, Relation.ReflTransGen (fun a b => 0 < P a b) x root

namespace RootedChain

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (M : RootedChain Ω) (B : Finset Ω)

private def atVisible (x : Ω) (b : B) : ℝ := if x = b.val then 1 else 0

/-- Probability that the first visible state is `b` and is reached within `n` steps.
A start already in the window is observed immediately. -/
def hitWithin : ℕ → Ω → B → ℝ
  | 0, x, b => atVisible B x b
  | n+1, x, b => if x ∈ B then atVisible B x b else ∑ y, M.P x y * hitWithin n y b

private theorem hw_visible (n : ℕ) (x : Ω) (hx : x ∈ B) (b : B) :
    M.hitWithin B n x b = atVisible B x b := by
  cases n <;> simp [hitWithin, hx]

theorem hitWithin_nonneg (n : ℕ) (x : Ω) (b : B) : 0 ≤ M.hitWithin B n x b := by
  induction n generalizing x with
  | zero => simp only [hitWithin, atVisible]; split <;> norm_num
  | succ n ih =>
    rw [hitWithin]
    split
    · unfold atVisible; split <;> norm_num
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (M.nonneg x y) (ih y)

omit [Fintype Ω] in
private theorem visible_sum (x : Ω) :
    (∑ b : B, atVisible B x b) = if x ∈ B then 1 else 0 := by
  unfold atVisible
  rw [← Finset.sum_subtype B (fun _ => Iff.rfl) (fun z => if x = z then (1 : ℝ) else 0)]
  simp

theorem hitWithin_sum_le_one (n : ℕ) (x : Ω) : (∑ b : B, M.hitWithin B n x b) ≤ 1 := by
  induction n generalizing x with
  | zero => simp only [hitWithin, visible_sum]; split <;> norm_num
  | succ n ih =>
    by_cases hx : x ∈ B
    · simp only [hw_visible _ _ _ _ hx, visible_sum, if_pos hx, le_refl]
    · simp only [hitWithin, if_neg hx]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      calc
        _ ≤ ∑ y, M.P x y * 1 := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (M.nonneg x y)
        _ = 1 := by simpa using M.rowSum x

theorem hitWithin_mono (x : Ω) (b : B) : Monotone (fun n => M.hitWithin B n x b) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero =>
    by_cases hx : x ∈ B
    · simp only [hw_visible _ _ _ _ hx, le_refl]
    · have hne : x ≠ b.val := fun h => hx (h ▸ b.property)
      rw [show M.hitWithin B 0 x b = 0 by simp [hitWithin, atVisible, hne]]
      exact M.hitWithin_nonneg B _ x b
  | succ n ih =>
    by_cases hx : x ∈ B
    · simp only [hw_visible _ _ _ _ hx, le_refl]
    · simp only [hitWithin, if_neg hx]
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (M.nonneg x y)

/-- Eventual first-hit probability, including observation at the starting state. -/
def hitting (x : Ω) (b : B) : ℝ := ⨆ n, M.hitWithin B n x b

theorem tendsto_hitting (x : Ω) (b : B) :
    Tendsto (fun n => M.hitWithin B n x b) atTop (𝓝 (M.hitting B x b)) := by
  apply tendsto_atTop_ciSup (M.hitWithin_mono B x b)
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (Finset.single_le_sum (fun c _ => M.hitWithin_nonneg B n x c) (Finset.mem_univ b)).trans
    (M.hitWithin_sum_le_one B n x)

theorem hitting_nonneg (x : Ω) (b : B) : 0 ≤ M.hitting B x b :=
  ge_of_tendsto' (M.tendsto_hitting B x b) fun n => M.hitWithin_nonneg B n x b

theorem hitting_visible (x : Ω) (hx : x ∈ B) (b : B) :
    M.hitting B x b = if x = b.val then 1 else 0 := by
  simp [hitting, M.hw_visible B _ x hx, atVisible]

/-- True first positive-time hit from a visible state, including a possible self-return. -/
def traceKernel (a b : B) : ℝ := ∑ y, M.P a.val y * M.hitting B y b

theorem hitting_hidden (x : Ω) (hx : x ∉ B) (b : B) :
    M.hitting B x b = ∑ y, M.P x y * M.hitting B y b := by
  apply tendsto_nhds_unique ((M.tendsto_hitting B x b).comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def, hitWithin, if_neg hx] using
    tendsto_finsetSum Finset.univ (fun y _ => (M.tendsto_hitting B y b).const_mul (M.P x y))

theorem traceKernel_nonneg (a b : B) : 0 ≤ M.traceKernel B a b :=
  Finset.sum_nonneg fun y _ => mul_nonneg (M.nonneg _ y) (M.hitting_nonneg B y b)

private theorem hitting_sum_visible (x : Ω) (hx : x ∈ B) : (∑ b : B, M.hitting B x b) = 1 := by
  simp only [M.hitting_visible B x hx]
  simpa only [atVisible, if_pos hx] using visible_sum B x

/-- An accessible visible root forces total first-hit probability one. At a point
where this probability is minimal, every positive-probability successor has the
same value until the path enters the window. -/
theorem hitting_sum (hr : M.root ∈ B) (x : Ω) : (∑ b : B, M.hitting B x b) = 1 := by
  let q (z : Ω) := ∑ b : B, M.hitting B z b
  have hle (z) : q z ≤ 1 :=
    le_of_tendsto' (tendsto_finsetSum Finset.univ fun b _ => M.tendsto_hitting B z b)
      (fun n => M.hitWithin_sum_le_one B n z)
  obtain ⟨z, _, min_at⟩ := Finset.exists_min_image Finset.univ q ⟨M.root, Finset.mem_univ _⟩
  have hmin (v) : q z ≤ q v := min_at v (Finset.mem_univ _)
  by_contra hex
  have hlt : q z < 1 := lt_of_le_of_lt (hmin x) (lt_of_le_of_ne (hle x) hex)
  have propagate {u v : Ω} (hu : q u = q z) (edge : 0 < M.P u v) : q v = q z := by
    have hidden : u ∉ B := fun h => hlt.ne (hu.symm.trans (M.hitting_sum_visible B u h))
    have harmonic : q u = ∑ w, M.P u w * q w := by
      dsimp [q]
      simp_rw [M.hitting_hidden B u hidden]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    have zero : (∑ w, M.P u w * (q w - q z)) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, M.rowSum, one_mul, ← harmonic, hu, sub_self]
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => mul_nonneg (M.nonneg u w) (sub_nonneg.mpr (hmin w)))).mp zero v (Finset.mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left edge.ne')
  have path_min {v : Ω} (path : Relation.ReflTransGen (fun a b => 0 < M.P a b) z v) :
      q v = q z := by
    induction path with
    | refl => rfl
    | tail _ step ih => exact propagate ih step
  exact hlt.ne ((path_min (M.toRoot z)).symm.trans (M.hitting_sum_visible B M.root hr))

theorem traceKernel_rowSum (hr : M.root ∈ B) (a : B) : (∑ b : B, M.traceKernel B a b) = 1 := by
  unfold traceKernel
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, M.hitting_sum B hr, mul_one]
  exact M.rowSum a

/-- The true trace inherits the old stationary weights after restriction. -/
theorem traceKernel_stationary (b : B) :
    (∑ a : B, M.mass a.val * M.traceKernel B a b) = M.mass b.val := by
  let H (x : Ω) := M.hitting B x b
  let incoming (x : Ω) := ∑ y, M.P x y * H y
  have total : (∑ x, M.mass x * incoming x) = ∑ x, M.mass x * H x := by
    dsimp [incoming]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, M.stationary]
  have outside : (∑ x ∈ Bᶜ, M.mass x * incoming x) = ∑ x ∈ Bᶜ, M.mass x * H x :=
    Finset.sum_congr rfl fun x hx => congrArg (M.mass x * ·) (M.hitting_hidden B x (Finset.mem_compl.mp hx) b).symm
  rw [← B.sum_add_sum_compl (fun x => M.mass x * incoming x),
    ← B.sum_add_sum_compl (fun x => M.mass x * H x), outside] at total
  have inside := add_right_cancel total
  change (∑ a : B, M.mass a.val * incoming a.val) = _
  rw [← Finset.sum_subtype B (fun _ => Iff.rfl) (fun x => M.mass x * incoming x), inside]
  calc
    _ = ∑ x ∈ B, if x = b.val then M.mass x else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        dsimp only [H]
        rw [M.hitting_visible B x hx]
        split <;> simp
    _ = _ := by simp [b.property]

theorem traceKernel_toRoot (hr : M.root ∈ B) (a : B) :
    Relation.ReflTransGen (fun u v => 0 < M.traceKernel B u v) a ⟨M.root, hr⟩ := by
  have lift {x : Ω} (path : Relation.ReflTransGen (fun u v => 0 < M.P u v) x M.root) :
      ∃ b : B, 0 < M.hitting B x b ∧
        Relation.ReflTransGen (fun u v => 0 < M.traceKernel B u v) b ⟨M.root, hr⟩ := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨⟨M.root, hr⟩, by simp [M.hitting_visible B M.root hr], .refl⟩
    | @head u v step _ ih =>
      obtain ⟨b, hb, bp⟩ := ih
      have arrival : 0 < ∑ z, M.P u z * M.hitting B z b :=
        lt_of_lt_of_le (mul_pos step hb) (Finset.single_le_sum
          (fun z _ => mul_nonneg (M.nonneg u z) (M.hitting_nonneg B z b)) (Finset.mem_univ v))
      by_cases hu : u ∈ B
      · exact ⟨⟨u, hu⟩, by simp [M.hitting_visible B u hu], bp.head arrival⟩
      · exact ⟨b, (M.hitting_hidden B u hu b).symm ▸ arrival, bp⟩
  obtain ⟨b, h, hp⟩ := lift (M.toRoot a.val)
  have e : a = b := by
    apply Subtype.ext
    by_contra hn
    simp [M.hitting_visible B a.val a.property, hn] at h
  exact e ▸ hp

/-- The Markov chain of successive visible observations. -/
def trace (hr : M.root ∈ B) : RootedChain B where
  root := ⟨M.root, hr⟩
  P := M.traceKernel B
  mass b := M.mass b.val
  nonneg := M.traceKernel_nonneg B
  rowSum := M.traceKernel_rowSum B hr
  positive b := M.positive b.val
  stationary := M.traceKernel_stationary B
  toRoot := M.traceKernel_toRoot B hr

theorem trace_meanVisits (hr : M.root ∈ B) :
    meanVisits (M.traceKernel B) ⟨M.root, hr⟩ Finset.univ = (∑ b ∈ B, M.mass b) / M.mass M.root := by
  let T := M.trace B hr
  have eq := meanVisits_eq T.root T.mass T.nonneg T.rowSum (fun x => (T.positive x).le)
    (T.positive T.root) T.stationary T.toRoot Finset.univ
  simpa only [T, trace, Finset.sum_subtype B (fun _ => Iff.rfl)] using eq

end
end RootedChain
end MarkovScattering.FiniteReturn


