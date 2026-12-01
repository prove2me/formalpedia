-- Prove2me | Definitions.hex_bd.hex_77.Def_MonotoneMVJump_CE_Thm4
-- name    : MonotoneMVJump_CE_Thm4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T05:02:31.265893+00:00
-- url     : https://prove2.me/theorems/bd77fe99-9da7-5dbc-a279-63831ad5f3d2
-- title:
--   Theorem 4 is false as formalized
-- statement:
--   **Theorem.** It is not true that, for every market satisfying the standing assumptions, the conditions of Proposition 1, a Hopf–Cole solution $G$, a factor process $Z$ and Assumption 1, the value of Problem 1 is
--   $$V(x,y,z,t)=-x+G(z,t)\,y\qquad(y>0)$$
--   together with the remaining assertions of Theorem 4.
--
--   In the counterexample market (jump sizes with $\int p^2d\nu<\infty$ but $\int|p|^3d\nu=\infty$, $G(z,s)=-e^{1-s}$), every MMV-admissible strategy has terminal wealth $X_1=x$ almost surely. Testing the inner supremum against the trivial Doléans-Dade measure gives
--   $$V(x,y,0,0)\ \ge\ E\big[-X_1-y\big]=-x-y\ >\ -x-e\,y=-x+G(0,0)\,y .$$
--
--   **Formalization Note** This file is one module of a machine-checked counterexample built for Theorems 4 and 9 of the source paper; it imports `Def_MonotoneMVJump_CE_MMV`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_69.hex_93.Def_MonotoneMVJump_CE_MMV
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open JacodTodorov10.LLN

section
variable {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} [IsProbabilityMeasure μp]
  (K : ℕ → Ωp → ℕ) (X : ℕ → ℕ → Ωp → ℝ≥0 × ℝ)
  (hK : ∀ k, Measurable (K k)) (hX : ∀ k n, Measurable (X k n))
  (hd : IsPoissonPointFamily K X mI μp)
include hK hX hd

/-- the value of Problem 1 in the counterexample market is at least `−x − y` -/
lemma problem1Value_ge (x y : ℝ) :
    ((-x - y : ℝ) : EReal) ≤ (M0 μp K X).problem1Value 0 x y Zf := by
  refine le_iInf fun π => le_iInf fun Y => le_iInf fun hA => ?_
  refine le_trans (le_of_eq ?_) (le_iSup_of_le (fun _ _ => (0 : ℝ)) <|
    le_iSup_of_le (fun _ _ => (0 : ℝ)) <| le_iSup_of_le (fun _ _ _ => (0 : ℝ)) <|
    le_iSup_of_le (fun _ _ => (1 : ℝ)) <| le_iSup_of_le (inMt_one K X hK hX hd) le_rfl)
  have hQ : (M0 μp K X).Qm (fun _ _ => (1 : ℝ)) = P0 μp := by
    simp only [Market.Qm, ENNReal.ofReal_one]
    exact withDensity_one
  have hY := Y_one_eq K X hK hX hd hA
  congr 1
  rw [Market.J, hQ, show (M0 μp K X).T = 1 from rfl]
  have : (fun ω => -Y 1 ω - y * (fun (_ : ℝ≥0) (_ : Ω0 Ωp) => (1 : ℝ)) 1 ω) =ᵐ[P0 μp]
      fun _ => -x - y := by
    filter_upwards [hY] with ω hω
    simp [hω]
  rw [integral_congr_ae this]
  simp

end

/-- Theorem 4 is false as formalized: in the counterexample market Assumption 1 holds but the
value of Problem 1 is at least `−x − y > −x + G(z,t) y`. -/
theorem theorem_4_false : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (M : Market Ω) (_ : M.Standing)
    (_ : PropOneConditions M) (G : ℝ → ℝ → ℝ) (_ : IsGSolution M G)
    (t : ℝ≥0) (_ : t < M.T) (z : ℝ) (Z : ℝ≥0 → Ω → ℝ) (_ : M.IsFactor t z Z)
    (_ : Assumption1 M G t Z) (x y : ℝ) (_ : 0 < y),
    ∃ (π η₁ η₂ : ℝ≥0 → Ω → ℝ) (ϕ : ℝ≥0 → Ω → ℝ → ℝ) (E X : ℝ≥0 → Ω → ℝ),
      (∀ᵐ ω ∂M.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T →
        η₁ s ω = etaStar1 M G Z s ω ∧ η₂ s ω = etaStar2 M G Z s ω ∧
          (∀ p, ϕ s ω p = phiStar M G Z s ω p) ∧ π s ω = mmvStrategyY M G y Z E s ω) ∧
      M.InMt t η₁ η₂ ϕ E ∧ M.AdmA t x Z π X ∧
      (∀ (π' X' η₁' η₂' : ℝ≥0 → Ω → ℝ) (ϕ' : ℝ≥0 → Ω → ℝ → ℝ) (E' : ℝ≥0 → Ω → ℝ),
        M.AdmA t x Z π' X' → M.InMt t η₁' η₂' ϕ' E' →
          M.J y X E' ≤ -x + G z t * y ∧ -x + G z t * y ≤ M.J y X' E) ∧
      M.problem1Value t x y Z = ((-x + G z t * y : ℝ) : EReal) ∧
      M.J y X E = -x + G z t * y ∧
      ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ᵐ ω ∂M.P,
        π s ω = mmvStrategyX M G x y z t Z X s ω) := by
  intro h
  obtain ⟨Ωp, mΩp, μp, K, X, hμ, hd⟩ := ProbabilityTheory.exists_isPoissonPointFamily mI
  haveI := hμ
  have hK := hd.measurable_count
  have hX := hd.measurable_point
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hval, _⟩ := h (M0 μp K X) (standing_M0 K X hK hX hd)
    (propOne _ _ _) Gce (isGSolution _ _ _) 0 (by show (0 : ℝ≥0) < 1; norm_num) 0 Zf
    (isFactor_Zf K X hK hX hd) (assumption1 (P0 μp) W0 (N00 K X) 0 Zf) 0 1 one_pos
  have hge := problem1Value_ge K X hK hX hd 0 1
  rw [hval, EReal.coe_le_coe_iff] at hge
  simp only [Gce, NNReal.coe_zero, sub_zero, neg_zero, zero_sub, mul_one, zero_add,
    neg_le_neg_iff] at hge
  have : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
  linarith

end MonotoneMVJump.Compare.CE


