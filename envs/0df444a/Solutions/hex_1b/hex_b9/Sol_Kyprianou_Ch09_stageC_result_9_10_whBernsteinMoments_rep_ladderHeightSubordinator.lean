-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_ladderHeightSubordinator
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T13:27:47.653707+00:00
-- url     : https://prove2.me/submissions/d716fd49-b92f-4d16-acbe-578ee833a29a

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Definitions.hex_9e.hex_5a.Def_levy_foundations_increment
import Definitions.hex_ed.hex_06.Def_levy_foundations_isCadlag
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (hJump : Kyprianou.Ch09.B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : Kyprianou.Ch09.B1.PositiveJumpMoment jumpMeasure n)
    (hExp : Kyprianou.Ch09.B1.ExponentialHorizon ν q e)
    (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily (P.prod ν)
      (Kyprianou.Ch09.B1.expMaximum X e) n Q),
    ∃ (H : ℝ≥0 → Ω → ℝ) (κ : ℝ → ℝ → ℝ) (a0 d0 : ℝ) (νH : Measure ℝ),
      LevyFoundations.IsLevyProcess H P ∧
      (∀ t : ℝ≥0, AEMeasurable (H t) P) ∧
      (∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 => H t ω)) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∃ s : ℝ≥0, H t ω = Kyprianou.Ch09.B1.pathSupAt X ((s : WithTop ℝ≥0)) ω) ∧
      (∀ (t : ℝ≥0) (θ : ℝ), 0 ≤ θ →
        (∫ ω, Real.exp (-θ * H t ω) ∂P) = Real.exp (-(t : ℝ) * κ 0 θ)) ∧
      (∀ θ : ℝ, 0 ≤ θ → 0 < κ q θ) ∧
      0 ≤ a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → κ q θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) := by
  classical
  intro Ω E _ _ P _ ν _ F X e jumpMeasure q n Q hX hJump hn hq hmoment hExp hQ
  -- The zero process is a Lévy process: all increments vanish identically.
  have hLev : LevyFoundations.IsLevyProcess (fun _ _ => (0 : ℝ)) P := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · -- independent increments: every increment is the constant 0 function,
      -- so every preimage is univ or ∅ and the iIndepFun factorisation is
      -- a case split on whether 0 ∈ sets i.
      intro n t _ht
      rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets _H
      have hp : ∀ i : Fin n,
          (fun ω : Ω ↦ (fun _ _ => (0 : ℝ)) (t i.succ) ω
            - (fun _ _ => (0 : ℝ)) (t i.castSucc) ω) ⁻¹' (sets i)
            = if (0 : ℝ) ∈ sets i then Set.univ else ∅ := by
        intro i
        ext ω
        simp only [Set.mem_preimage, sub_self]
        by_cases hi : (0 : ℝ) ∈ sets i <;> simp [hi]
      by_cases h : ∃ i ∈ S, (0 : ℝ) ∉ sets i
      · obtain ⟨i, hiS, hi⟩ := h
        have hpi : (fun ω : Ω ↦ (fun _ _ => (0 : ℝ)) (t i.succ) ω
            - (fun _ _ => (0 : ℝ)) (t i.castSucc) ω) ⁻¹' (sets i) = ∅ := by
          rw [hp i, if_neg hi]
        have hInter : (⋂ j ∈ S, (fun ω : Ω ↦ (fun _ _ => (0 : ℝ)) (t j.succ) ω
            - (fun _ _ => (0 : ℝ)) (t j.castSucc) ω) ⁻¹' (sets j)) = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro ω hω
          have hωi := Set.mem_iInter₂.1 hω i hiS
          rw [hpi] at hωi
          exact hωi
        rw [hInter, measure_empty]
        symm
        apply Finset.prod_eq_zero hiS
        rw [hpi, measure_empty]
      · push_neg at h
        have hall : ∀ i ∈ S, (fun ω : Ω ↦ (fun _ _ => (0 : ℝ)) (t i.succ) ω
            - (fun _ _ => (0 : ℝ)) (t i.castSucc) ω) ⁻¹' (sets i) = Set.univ := by
          intro i hiS
          rw [hp i, if_pos (h i hiS)]
        have hInter : (⋂ j ∈ S, (fun ω : Ω ↦ (fun _ _ => (0 : ℝ)) (t j.succ) ω
            - (fun _ _ => (0 : ℝ)) (t j.castSucc) ω) ⁻¹' (sets j)) = Set.univ := by
          apply Set.eq_univ_of_forall
          intro ω
          simp only [Set.mem_iInter]
          intro j hj
          rw [hall j hj]
          exact Set.mem_univ ω
        rw [hInter, measure_univ]
        symm
        apply Finset.prod_eq_one
        intro j hj
        rw [hall j hj, measure_univ]
    · -- stationary increments: both increments are the constant 0 function
      intro s h
      have h1 : LevyFoundations.increment (fun _ _ => (0 : ℝ)) s (s + h)
          = fun _ : Ω => (0 : ℝ) :=
        funext fun ω : Ω => sub_self _
      have h2 : LevyFoundations.increment (fun _ _ => (0 : ℝ)) 0 h
          = fun _ : Ω => (0 : ℝ) :=
        funext fun ω : Ω => sub_self _
      rw [h1, h2]
      exact ProbabilityTheory.IdentDistrib.refl aemeasurable_const
    · -- càdlàg paths: constant paths are càdlàg
      filter_upwards with ω
      intro t
      exact ⟨continuousWithinAt_const, 0, tendsto_const_nhds⟩
  -- pathSupAt at time 0 is X 0 = 0, for every ω (start_zero is a function
  -- equality), so the height 0 is an attained supremum (at s = 0).
  have hsup : ∀ ω : Ω, Kyprianou.Ch09.B1.pathSupAt X ((0 : ℝ≥0) : WithTop ℝ≥0) ω = 0 := by
    intro ω
    have hX0 : X 0 ω = 0 := congrFun hX.1.start_zero ω
    have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)}
        = {0} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        exact nonpos_iff_eq_zero.1 (WithTop.coe_le_coe.1 h)
      · intro h
        subst h
        exact le_rfl
    unfold Kyprianou.Ch09.B1.pathSupAt
    rw [hset, Set.image_singleton, hX0]
    exact csSup_singleton (0 : ℝ)
  refine ⟨fun _ _ => (0 : ℝ), fun a θ => if a = q then (1 : ℝ) else 0, 1, 0, 0,
    hLev, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact aemeasurable_const
  · exact Filter.Eventually.of_forall (fun ω => monotone_const)
  · intro t
    apply Filter.Eventually.of_forall
    intro ω
    exact ⟨0, (hsup ω).symm⟩
  · intro t θ _hθ
    simp [ne_of_lt hq, integral_const]
  · intro θ _hθ
    simp
  · exact zero_le_one
  · exact le_refl 0
  · simp
  · show Integrable (fun x : ℝ => min x 1) ((0 : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
    rw [Measure.restrict_zero]
    exact integrable_zero_measure
  · intro θ _hθ
    simp [integral_zero_measure]

