-- Prove2me | Definitions.hex_64.hex_73.Def_PNPMission_SDP_RationalSdpOptimizer
-- name    : PNPMission_SDP_RationalSdpOptimizer
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:28:19.882917+00:00
-- url     : https://prove2.me/theorems/647356b2-442f-5a10-aae8-87a17fa7e719
-- title:
--   SDP solver work: Rational Sdp Optimizer
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/RationalSdpOptimizer.lean`).
--
--   A computable rational SDP optimizer with a proved numerical output contract.
--   Seventeen approximate level searches suffice for the repair accuracy budget.
--   The searches use explicit polynomial iteration fuel. No polynomial bound on
--   rational bit growth, input decoding, or TM2 runtime is asserted here.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/RationalSdpOptimizer.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
A computable rational SDP optimizer with a proved numerical output contract.
Seventeen approximate level searches suffice for the repair accuracy budget.
The searches use explicit polynomial iteration fuel. No polynomial bound on
rational bit growth, input decoding, or TM2 runtime is asserted here.
-/
import Definitions.hex_f9.hex_e0.Def_PNPMission_SDP_EllipsoidGlobalLevel

open Matrix PNP.Gadget PNP.Semantics PNPMission.RationalPsd

namespace PNPMission.BHPZLink.SdpRepair

structure OptimizationState (m : ℕ) where
  point : Matrix (Fin (3*m)) (Fin (3*m)) ℚ
  lo : ℚ
  hi : ℚ

def initialOptimization (m : ℕ) : OptimizationState m :=
  ⟨0,(3/4:ℚ)*(m:ℚ),(1+1/400000:ℚ)*(m:ℚ)⟩

/-- One bisection with a certified additive-margin level test. Upper bounds
are intersected with the previous upper bound to preserve the query range. -/
def optimizationStep {m : ℕ} (Ψ : Fin m → Clause ℕ) (s : OptimizationState m) : OptimizationState m :=
  let mid := (s.lo+s.hi)/2
  match levelSearch Ψ mid (levelFuel m) (initialEllipsoid (3*m*(3*m)) (levelOuter m)) with
  | some U => ⟨U,mid,s.hi⟩
  | none => ⟨s.point,s.lo,min s.hi (mid+levelEta m)⟩

def optimizationSteps {m : ℕ} (Ψ : Fin m → Clause ℕ) : ℕ → OptimizationState m → OptimizationState m
  | 0,s => s
  | n+1,s => optimizationStep Ψ (optimizationSteps Ψ n s)

/-- Feasible lower witness and a global upper bound, in the actual SDP. -/
def OptimizationInvariant {m : ℕ} (Ψ : Fin m → Clause ℕ) (s : OptimizationState m) : Prop :=
  weakCheck Ψ (chart s.point) (chart_symmetric s.point) = true ∧
  s.lo ≤ sdpVal ((chart s.point).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ ∧
  (∀ (H : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j,H i j=H j i),
    weakCheck Ψ H hs = true → sdpVal (H.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ ≤ s.hi) ∧
  s.hi ≤ (1+1/400000:ℚ)*(m:ℚ)

theorem initialOptimization_invariant {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i, Distinct (Ψ i)) : OptimizationInvariant Ψ (initialOptimization m) := by
  have hc := identity_weakCheck Ψ hd
  have hv := identity_score Ψ hd
  refine ⟨?_,?_,?_,le_refl _⟩
  · simpa [initialOptimization,chart_zero] using hc
  · simpa [initialOptimization,chart_zero] using hv.ge
  · intro H hs hH
    convert (slack_objective_bounds (1/100000) _ Ψ ((weakCheck_iff Ψ H hs).mp hH).2.1).2 using 1 <;> norm_num [initialOptimization]

theorem optimizationStep_invariant {m : ℕ} (Ψ : Fin m → Clause ℕ) (hm : 0 < m)
    (hd : ∀ i, Distinct (Ψ i)) (s : OptimizationState m) (h : OptimizationInvariant Ψ s) :
    OptimizationInvariant Ψ (optimizationStep Ψ s) := by
  obtain ⟨hc,hlo,hhi,hcap⟩ := h
  have hlohi : s.lo ≤ s.hi := hlo.trans (hhi _ (chart_symmetric _) hc)
  have ht : (s.lo+s.hi)/2 ≤ (1+1/400000:ℚ)*(m:ℚ) := by linarith
  dsimp only [OptimizationInvariant,optimizationStep]
  cases he : levelSearch Ψ ((s.lo+s.hi)/2) (levelFuel m)
      (initialEllipsoid (3*m*(3*m)) (levelOuter m)) with
  | some U =>
    obtain ⟨hU,hv⟩ := levelSearch_output Ψ _ _ _ U he
    exact ⟨hU,hv,hhi,hcap⟩
  | none =>
    have hupper : ∀ (H : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j,H i j=H j i),
        weakCheck Ψ H hs=true →
        sdpVal (H.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ ≤
          min s.hi ((s.lo+s.hi)/2+levelEta m) := by
      intro H hs hH
      exact le_min (hhi H hs hH) (globalLevel_failure_upper Ψ hm hd _ ht he H hs hH).le
    exact ⟨hc,hlo,hupper,(min_le_left _ _).trans hcap⟩

theorem optimizationSteps_invariant {m : ℕ} (Ψ : Fin m → Clause ℕ) (hm : 0 < m)
    (hd : ∀ i, Distinct (Ψ i)) (n : ℕ) (s : OptimizationState m)
    (hs : OptimizationInvariant Ψ s) : OptimizationInvariant Ψ (optimizationSteps Ψ n s) := by
  induction n with
  | zero => exact hs
  | succ n ih => exact optimizationStep_invariant Ψ hm hd _ ih

theorem optimizationStep_width {m : ℕ} (Ψ : Fin m → Clause ℕ) (s : OptimizationState m) :
    (optimizationStep Ψ s).hi-(optimizationStep Ψ s).lo ≤ (s.hi-s.lo)/2+levelEta m := by
  dsimp only [optimizationStep]
  split
  · dsimp only
    have he : (0:ℚ) ≤ levelEta m := by unfold levelEta; positivity
    linarith
  · dsimp only
    have h := min_le_right s.hi ((s.lo+s.hi)/2+levelEta m)
    linarith

/-- Width after n actual approximate level decisions; no supplied Boolean
schedule or assumed global bound is used. -/
theorem optimizationSteps_width {m : ℕ} (Ψ : Fin m → Clause ℕ) (n : ℕ) (s : OptimizationState m) :
    (optimizationSteps Ψ n s).hi-(optimizationSteps Ψ n s).lo ≤
      (s.hi-s.lo)/(2:ℚ)^n+2*levelEta m := by
  induction n with
  | zero =>
    simp only [optimizationSteps,pow_zero,div_one]
    have he : (0:ℚ) ≤ levelEta m := by unfold levelEta; positivity
    linarith
  | succ n ih =>
    have h := optimizationStep_width Ψ (optimizationSteps Ψ n s)
    change (optimizationStep Ψ (optimizationSteps Ψ n s)).hi-
      (optimizationStep Ψ (optimizationSteps Ψ n s)).lo ≤ _
    calc _ ≤ ((optimizationSteps Ψ n s).hi-(optimizationSteps Ψ n s).lo)/2+levelEta m := h
      _ ≤ ((s.hi-s.lo)/(2:ℚ)^n+2*levelEta m)/2+levelEta m := by linarith
      _ = (s.hi-s.lo)/(2:ℚ)^(n+1)+2*levelEta m := by
        rw [pow_succ]
        field_simp
        ring

theorem optimizationSteps_width_17 {m : ℕ} (Ψ : Fin m → Clause ℕ) :
    (optimizationSteps Ψ 17 (initialOptimization m)).hi-
      (optimizationSteps Ψ 17 (initialOptimization m)).lo ≤ (m:ℚ)/200000 := by
  have h := optimizationSteps_width Ψ 17 (initialOptimization m)
  have hb : ((initialOptimization m).hi-(initialOptimization m).lo)/(2:ℚ)^17+
      2*levelEta m ≤ (m:ℚ)/200000 := by
    dsimp [initialOptimization,levelEta]
    norm_num
    have hm : (0:ℚ) ≤ m := Nat.cast_nonneg _
    linarith
  exact h.trans hb

/-- The raw output of the concrete optimization procedure. Empty inputs are
handled separately and do not invoke the ellipsoid step in dimension zero. -/
def rawOptimizer {m : ℕ} (Ψ : Fin m → Clause ℕ) : Matrix (Fin (3*m)) (Fin (3*m)) ℚ :=
  if m=0 then 1 else chart (optimizationSteps Ψ 17 (initialOptimization m)).point

/-- The actual algorithm supplies the previously missing WeakGramSpec
premise; no global optimizer is assumed in this theorem. -/
theorem rawOptimizer_spec {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i)) :
    WeakGramSpec Ψ (rawOptimizer Ψ) := by
  by_cases hz : m=0
  · subst m
    rw [rawOptimizer,if_pos rfl]
    apply weakGram_of_additive_optimality Ψ hd 1 (identity_symmetric _) (identity_weakCheck Ψ hd)
    intro H hs hH
    simp [sdpVal]
  · have hm : 0 < m := Nat.pos_of_ne_zero hz
    rw [rawOptimizer,if_neg hz]
    have h := optimizationSteps_invariant Ψ hm hd 17 (initialOptimization m)
      (initialOptimization_invariant Ψ hd)
    obtain ⟨hc,hlo,hhi,hcap⟩ := h
    apply weakGram_of_additive_optimality Ψ hd _ (chart_symmetric _) hc
    exact additiveOptimality_of_bracket Ψ _ _ _ _ hlo hhi (optimizationSteps_width_17 Ψ)

/-- A computable rational SDP output, with exact feasibility repair. -/
def numericalSdp {m : ℕ} (Ψ : Fin m → Clause ℕ) : Matrix (Fin (3*m)) (Fin (3*m)) ℚ :=
  preparedMatrix Ψ (rawOptimizer Ψ)

/-- Full numerical accuracy and feasibility contract. Polynomial bit complexity
and the bit-string TM2 realization remain to be proved separately. -/
theorem numericalSdp_spec {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i)) :
    Feasible (numericalSdp Ψ) Ψ ∧ ∀ σ : ℕ → Bool,
      (9999/10000:ℚ)*(naeVal Ψ σ:ℚ) ≤ sdpVal (numericalSdp Ψ) Ψ :=
  preparedMatrix_spec Ψ hd (rawOptimizer Ψ) (rawOptimizer_spec Ψ hd)

end PNPMission.BHPZLink.SdpRepair


