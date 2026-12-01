-- Prove2me | Definitions.hex_ef.hex_cb.Def_MonotoneMVJump_CE_Factor
-- name    : MonotoneMVJump_CE_Factor
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:55:00.935656+00:00
-- url     : https://prove2.me/theorems/efcb44aa-a908-512a-a898-904e531a5664
-- title:
--   The factor process of the counterexample
-- statement:
--   With $a\equiv0$, $b\equiv1$, $\rho_W=0$, $\bar\rho_W=1$, the factor equation $dZ_s=dW^2_s$ from $Z_0=0$ is solved by $Z_s=W^2_{s\wedge1}-W^2_0$; it has continuous paths and is a factor process on $[0,1]$ in the sense of the formalization.
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_a1.hex_fb.Def_MonotoneMVJump_CE_Std

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open JacodTodorov10.LLN

lemma isCadlag_of_continuous {x : ℝ≥0 → ℝ} (hx : Continuous x) :
    KurtzProtter91.Integrals.IsCadlag x :=
  ⟨fun t => hx.continuousAt.continuousWithinAt,
    fun t _ => ⟨x t, hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩

lemma compSum_zero {Ω : Type*} (ν : Measure ℝ) (N : Ω → Set (ℝ≥0 × ℝ)) (ε : ℝ) (s : ℝ≥0)
    (ω : Ω) : compSum ν N (fun _ _ _ => 0) ε s ω = 0 := by
  simp [compSum]

variable {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} [IsProbabilityMeasure μp]
  (K : ℕ → Ωp → ℕ) (X : ℕ → ℕ → Ωp → ℝ≥0 × ℝ)

omit [MeasurableSpace Ωp] in
/-- finitely many atoms in bounded time windows, for every sample point -/
lemma N00_finite (ω : Ω0 Ωp) (T : ℝ≥0) : {q | q ∈ N00 K X ω ∧ q.1 ≤ T}.Finite := by
  by_cases hg : ω.2.2 ∈ good K X
  · have hfin := hg.2.2 (⌈(T : ℝ)⌉₊)
    refine (hfin.image (fun i => Aat X i ω.2.2)).subset ?_
    rintro q ⟨⟨i, ⟨hi, _⟩, rfl⟩, hq⟩
    refine ⟨i, ⟨hi, ?_⟩, rfl⟩
    have : ((Aat X i ω.2.2).1 : ℝ) ≤ ⌈(T : ℝ)⌉₊ := (NNReal.coe_le_coe.mpr hq).trans (Nat.le_ceil _)
    exact_mod_cast this
  · convert Set.finite_empty
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨i, ⟨_, hi⟩, _⟩
    exact absurd hi hg

/-- the factor process `Z = W²` (stopped at `T = 1`) -/
noncomputable def Zf : ℝ≥0 → Ω0 Ωp → ℝ := fun s ω => W0 (min 1 s) ω 1 - W0 0 ω 1

instance isProb_M0 : IsProbabilityMeasure (M0 μp K X).P := by
  show IsProbabilityMeasure (P0 μp); infer_instance

variable (hK : ∀ k, Measurable (K k)) (hX : ∀ k n, Measurable (X k n))
  (hd : IsPoissonPointFamily K X mI μp)
include hK hX hd

lemma isFactor_Zf : (M0 μp K X).IsFactor 0 0 (Zf (Ωp := Ωp)) := by
  have hcont : ∀ᵐ ω ∂(P0 μp), Continuous fun u => Zf (Ωp := Ωp) u ω := by
    filter_upwards [(isBrownian_lift μp (mp2 μp)).cont] with ω hω
    exact ((hω.comp (continuous_const.min continuous_id)).sub continuous_const)
  refine ⟨⟨?_, ?_, ?_⟩, hcont⟩
  · intro s
    have h1 : Measurable[(M0 μp K X).filt s] (fun ω => W0 (Ωp := Ωp) (min 1 s) ω 1) :=
      ((measurable_pi_apply 1).comp (measurable_filt_W0 K X (min 1 s))).mono
        ((M0 μp K X).filt.mono (min_le_right 1 s)) le_rfl
    have h2 : Measurable[(M0 μp K X).filt s] (fun ω => W0 (Ωp := Ωp) 0 ω 1) :=
      ((measurable_pi_apply 1).comp (measurable_filt_W0 K X 0)).mono
        ((M0 μp K X).filt.mono (zero_le : (0 : ℝ≥0) ≤ s)) le_rfl
    exact (h1.sub h2).stronglyMeasurable
  · filter_upwards [hcont] with ω hω using isCadlag_of_continuous hω
  · refine ⟨fun _ _ => 0, fun u ω => (M0 μp K X).W (min (M0 μp K X).T u) ω 1 -
      (M0 μp K X).W 0 ω 1, ?_, ?_, ?_⟩
    · have : (fun u ω => if (0 : ℝ≥0) < u then (M0 μp K X).b (Zf u ω) * (M0 μp K X).ρW else 0)
          = fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (0 : ℝ) := by
        funext u ω; simp [M0, mkt]
      rw [this]; exact isItoIntegral_zero
    · have : (fun u ω => if (0 : ℝ≥0) < u then (M0 μp K X).b (Zf u ω) * (M0 μp K X).ρbarW
          else 0) = fun (u : ℝ≥0) (_ : Ω0 Ωp) => if 0 < u then (1 : ℝ) else 0 := by
        funext u ω; simp [M0, mkt]
      rw [this]
      exact isItoIntegral_one (incHyp_W0 K X hK hX hd 1).meas
    · intro s _ _
      refine Eventually.of_forall fun ω => ⟨?_, ?_, ?_, ?_⟩
      · exact (N00_finite K X ω (M0 μp K X).T).subset fun q hq => ⟨hq.1, hq.2.2⟩
      · have : (fun u : ℝ => (M0 μp K X).a (Zf u.toNNReal ω)) = fun _ => 0 := by
          funext u; simp [M0, mkt]
        rw [this]; exact integrableOn_zero
      · exact integrable_zero _ _ _
      · have h0 : (fun (ω' : Ω0 Ωp) (u : ℝ≥0) (p : ℝ) => if (0 : ℝ≥0) < u then (0 : ℝ) else 0)
            = fun _ _ _ => 0 := by funext; simp
        simp only [h0, compSum_zero, sub_self, add_zero]
        simp [Zf, M0, mkt]

end MonotoneMVJump.Compare.CE


