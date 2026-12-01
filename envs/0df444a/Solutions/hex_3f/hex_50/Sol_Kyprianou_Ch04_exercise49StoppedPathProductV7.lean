-- Prove2me | solution 1 for Kyprianou.Ch04.exercise49StoppedPathProductV7
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T23:12:07.12193+00:00
-- url     : https://prove2.me/submissions/f859ef43-be3e-4a85-886a-b3a659883d5f

import Mathlib
import Theorems.hex_51.hex_13.Thm_Kyprianou_Ch04_exercise49StoppedRectangleV7
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ)
    (a : Ω → NNReal) (ha : ∀ w, τ w ≠ ⊤ → τ w = (a w : WithTop NNReal))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ w t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hmA : Measurable a) (hProg : IsStronglyProgressive F X)
    (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
      Measure.map (fun w u => X (s+u) w - X s w) (P.restrict B) =
        P B • Measure.map (fun w u => X u w) P) :
    let D : Set Ω := {w | τ w ≠ ⊤}
    let I : Ω → ℝ := fun w => -X (a w) w
    let Z : Ω → NNReal → ℝ := fun w u => X (a w + u) w - X (a w) w
    Measure.map (fun w => (I w, Z w)) (P.restrict D) =
      (Measure.map I (P.restrict D)).prod (Measure.map (fun w u => X u w) P) := by
  show Measure.map (fun w => (-X (a w) w, fun u => X (a w + u) w - X (a w) w))
        (P.restrict {w | τ w ≠ ⊤}) =
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})).prod
        (Measure.map (fun w u => X u w) P)
  -- The set `{τ ≠ ⊤}` is measurable: it is a countable union of sublevel sets.
  have hD : MeasurableSet {w | τ w ≠ ⊤} := by
    have hDeq : {w | τ w ≠ ⊤}
        = ⋃ n : ℕ, {w | τ w ≤ ((n : NNReal) : WithTop NNReal)} := by
      ext w
      simp only [mem_iUnion, mem_setOf_eq]
      constructor
      · intro hw
        obtain ⟨t, ht⟩ : ∃ t : NNReal, (t : WithTop NNReal) = τ w :=
          WithTop.ne_top_iff_exists.mp hw
        refine ⟨⌈t⌉₊, ?_⟩
        rw [← ht]
        exact_mod_cast Nat.le_ceil t
      · rintro ⟨n, hn⟩ htop
        rw [htop] at hn
        exact (lt_irrefl (⊤ : WithTop NNReal)) (lt_of_le_of_lt hn (WithTop.coe_lt_top _))
    rw [hDeq]
    exact MeasurableSet.iUnion (fun n => hτ.measurable' measurableSet_Iic)
  -- On `{τ ≠ ⊤}`, the stopped value at `τ` is `X (a w) w`.
  have htop : ∀ w ∈ {w | τ w ≠ ⊤}, (τ w).untopA = a w := by
    intro w hw
    rw [ha w hw, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hmeas : Measurable (stoppedValue X τ) :=
    (measurable_stoppedValue hProg hτ).mono hτ.measurableSpace_le le_rfl
  have hstop : ∀ w ∈ {w | τ w ≠ ⊤}, stoppedValue X τ w = X (a w) w := by
    intro w hw
    show X (τ w).untopA w = X (a w) w
    rw [htop w hw]
  -- The shifted time `a w + u` on `{τ ≠ ⊤}` is again a stopping time.
  have hσ : ∀ u : NNReal, IsStoppingTime F
      (fun w => if τ w = ⊤ then ⊤ else ((a w + u : NNReal) : WithTop NNReal)) := by
    intro u j
    by_cases huj : u ≤ j
    · have hset : {w | (if τ w = ⊤ then ⊤ else ((a w + u : NNReal) : WithTop NNReal))
            ≤ (j : WithTop NNReal)}
          = {w | τ w ≤ ((j - u : NNReal) : WithTop NNReal)} := by
        ext w
        simp only [mem_setOf_eq]
        by_cases hw : τ w = ⊤
        · rw [if_pos hw, hw]
          constructor
          · intro h
            exact False.elim ((lt_irrefl (⊤ : WithTop NNReal))
              (lt_of_le_of_lt h (WithTop.coe_lt_top _)))
          · intro h
            exact False.elim ((lt_irrefl (⊤ : WithTop NNReal))
              (lt_of_le_of_lt h (WithTop.coe_lt_top _)))
        · rw [if_neg hw, ha w hw]
          constructor
          · intro h
            have h' : a w + u ≤ j := by exact_mod_cast h
            have hle : a w ≤ (a w + u) - u := by rw [add_tsub_cancel_right]
            have := tsub_le_tsub h' (le_refl u)
            exact_mod_cast le_trans hle this
          · intro h
            have h' : a w ≤ j - u := by exact_mod_cast h
            have hle : a w + u ≤ (j - u) + u := add_le_add h' (le_refl u)
            rw [tsub_add_cancel_of_le huj] at hle
            exact_mod_cast hle
      rw [hset]
      exact F.mono (by exact tsub_le_self) _ (hτ.measurableSet_le (j - u))
    · have hset : {w | (if τ w = ⊤ then ⊤ else ((a w + u : NNReal) : WithTop NNReal))
            ≤ (j : WithTop NNReal)} = ∅ := by
        ext w
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        by_cases hw : τ w = ⊤
        · rw [if_pos hw]
          exact fun h => (lt_irrefl (⊤ : WithTop NNReal))
            (lt_of_le_of_lt h (WithTop.coe_lt_top _))
        · rw [if_neg hw]
          intro h
          have h' : a w + u ≤ j := by exact_mod_cast h
          exact huj (le_trans (by simp : u ≤ a w + u) h')
      rw [hset]
      exact @MeasurableSet.empty Ω (F j)
  have hstopσ : ∀ (u : NNReal) w, w ∈ {w | τ w ≠ ⊤} →
      stoppedValue X (fun w => if τ w = ⊤ then ⊤ else ((a w + u : NNReal) : WithTop NNReal)) w
        = X (a w + u) w := by
    intro u w hw
    show X ((if τ w = ⊤ then ⊤ else ((a w + u : NNReal) : WithTop NNReal))).untopA w
      = X (a w + u) w
    rw [if_neg hw, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  -- AEMeasurability of the deficit under `P.restrict {τ ≠ ⊤}`.
  have hI : AEMeasurable (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤}) := by
    apply AEMeasurable.congr (hmeas.neg.aemeasurable)
    rw [Filter.EventuallyEq, ae_restrict_iff' hD]
    exact Filter.Eventually.of_forall (fun w hw => by
      show -(stoppedValue X τ w) = -X (a w) w
      rw [hstop w hw])
  -- AEMeasurability of the post-stopping path under `P.restrict {τ ≠ ⊤}`.
  have hmeasσ : ∀ u : NNReal, Measurable
      (stoppedValue X (fun w => if τ w = ⊤ then ⊤ else ((a w + u : NNReal) : WithTop NNReal))) :=
    fun u => (measurable_stoppedValue hProg (hσ u)).mono (hσ u).measurableSpace_le le_rfl
  have hZ : AEMeasurable (fun w u => X (a w + u) w - X (a w) w)
      (P.restrict {w | τ w ≠ ⊤}) := by
    apply AEMeasurable.congr
      ((measurable_pi_lambda _ (fun u => (hmeasσ u).sub hmeas)).aemeasurable)
    rw [Filter.EventuallyEq, ae_restrict_iff' hD]
    exact Filter.Eventually.of_forall (fun w hw => by
      funext u
      show stoppedValue X (fun w => if τ w = ⊤ then ⊤
          else ((a w + u : NNReal) : WithTop NNReal)) w - stoppedValue X τ w
        = X (a w + u) w - X (a w) w
      rw [hstopσ u w hw, hstop w hw])
  have hpair : AEMeasurable (fun w => (-X (a w) w, fun u => X (a w + u) w - X (a w) w))
      (P.restrict {w | τ w ≠ ⊤}) := hI.prodMk hZ
  have hX : AEMeasurable (fun w u => X u w) P :=
    (measurable_pi_lambda _ (fun u => hm u)).aemeasurable
  -- Rectangle identity: the child lemma plus `prod_prod`.
  have hrect : ∀ (A : Set ℝ) (C : Set (NNReal → ℝ)), MeasurableSet A → MeasurableSet C →
      (Measure.map (fun w => (-X (a w) w, fun u => X (a w + u) w - X (a w) w))
        (P.restrict {w | τ w ≠ ⊤})) (A ×ˢ C)
        = ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})).prod
            (Measure.map (fun w u => X u w) P)) (A ×ˢ C) := by
    intro A C hA hC
    rw [Measure.prod_prod, Measure.map_apply_of_aemeasurable hpair (hA.prod hC),
      Measure.map_apply_of_aemeasurable hI hA]
    exact Kyprianou.Ch04.exercise49StoppedRectangleV7 F X τ hτ a ha P hm hr hmA hProg hDet
      A hA C hC
  -- Total masses agree.
  have huniv : ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})).prod
        (Measure.map (fun w u => X u w) P)) Set.univ
      = (Measure.map (fun w => (-X (a w) w, fun u => X (a w + u) w - X (a w) w))
          (P.restrict {w | τ w ≠ ⊤})) Set.univ := by
    have h := hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    rw [Set.univ_prod_univ] at h
    exact h.symm
  -- Assemble by the π-system of rectangles.
  haveI : IsFiniteMeasure (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hI MeasurableSet.univ, Set.preimage_univ,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top P Set.univ)⟩
  refine (MeasureTheory.ext_of_generate_finite _
    generateFrom_prod.symm isPiSystem_prod ?_ huniv).symm
  rintro s ⟨A, hA, C, hC, rfl⟩
  exact (hrect A C hA hC).symm
