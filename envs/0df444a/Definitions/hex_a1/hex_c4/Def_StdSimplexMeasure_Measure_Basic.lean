-- Prove2me | Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
-- name    : StdSimplexMeasure_Measure_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T06:22:34.827443+00:00
-- url     : https://prove2.me/theorems/a1c45322-ce47-4977-b2a3-4ccc15da2d06
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Basic.lean

module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Dirac
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_13.hex_de.Thm_continuous_stdSimplexFreeCoordSwap
public import Theorems.hex_43.hex_7e.Thm_isClosedEmbedding_stdSimplexCoordMap
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_8e.hex_4e.Thm_stdSimplexCoordMap_comp_freeCoordSwap
public import Theorems.hex_7b.hex_95.Thm_stdSimplexCoordMap_comp_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


set_option autoImplicit true
@[expose] public section
public section
@[expose] section
noncomputable section StdSimplexCoordinateMeasure
namespace MeasureTheory.Measure
variable {ι : Type*} [Fintype ι]
open scoped Classical
theorem measurable_stdSimplexCoordMap (i : ι) :
    Measurable (stdSimplexCoordMap (R := ℝ) i) :=
  (continuous_stdSimplexCoordMap i).measurable
def stdSimplexMeasureAt (i : ι) : Measure (ι → ℝ) := by
  classical
  exact Measure.map (stdSimplexCoordMap (R := ℝ) i) volume
theorem stdSimplexMeasureAt_map_perm (i : ι) (σ : Equiv.Perm ι) :
  Measure.map (fun u => u ∘ σ)
    (stdSimplexMeasureAt (σ i)) = stdSimplexMeasureAt i := by
  let e : {j : ι // j ≠ i} ≃ {j : ι // j ≠ σ i} := {
    toFun j := ⟨σ j, fun h => j.property (σ.injective h)⟩
    invFun j := ⟨σ.symm j, fun h => j.property (by simpa using congrArg σ h)⟩
    left_inv j := by ext; simp
    right_inv j := by ext; simp
  }
  let T := MeasurableEquiv.piCongrLeft
    (fun _ : {j : ι // j ≠ i} => ℝ) e.symm
  have hT : Measure.map T volume = volume :=
    (volume_measurePreserving_piCongrLeft
      (fun _ : {j : ι // j ≠ i} => ℝ) e.symm).map_eq
  unfold stdSimplexMeasureAt
  calc
    Measure.map (fun u => u ∘ σ) (Measure.map (stdSimplexCoordMap (σ i)) volume) =
        Measure.map ((fun u => u ∘ σ) ∘ stdSimplexCoordMap (σ i)) volume := by
          exact Measure.map_map
            (continuous_pi (fun j => continuous_apply (σ j)) |>.measurable)
            (measurable_stdSimplexCoordMap (σ i))
    _ = Measure.map (stdSimplexCoordMap i ∘ T) volume := by
      congr 1
      funext x
      have hTx : T x = fun ⟨j, hj⟩ => x ⟨σ j, fun h => hj (σ.injective h)⟩ := by
        funext j
        change T x j = x (e j)
        rw [show j = e.symm (e j) by simp]
        rw [MeasurableEquiv.piCongrLeft_apply_apply]
        exact congrArg x (e.apply_symm_apply (e j)).symm
      change stdSimplexCoordMap (σ i) x ∘ σ = stdSimplexCoordMap i (T x)
      rw [hTx]
      exact stdSimplexCoordMap_comp_perm i σ x
    _ = Measure.map (stdSimplexCoordMap i) (Measure.map T volume) := by
      exact (Measure.map_map (measurable_stdSimplexCoordMap i) T.measurable).symm
    _ = Measure.map (stdSimplexCoordMap i) volume := by rw [hT]
theorem stdSimplexMeasureAt_swap (i j : ι) :
    Measure.map (fun x => x ∘ Equiv.swap i j) (stdSimplexMeasureAt i) =
      stdSimplexMeasureAt j := by
  simpa [Equiv.swap_apply_def] using
    (stdSimplexMeasureAt_map_perm j (Equiv.swap i j))
theorem map_stdSimplexFreeCoordSwap_volume (i j : ι) (hij : i ≠ j) :
    Measure.map (stdSimplexFreeCoordSwap (R := ℝ) i j hij) volume = volume := by
  let α := {q : ι // q ≠ i}
  let ji : α := ⟨j, Ne.symm hij⟩
  let L := stdSimplexFreeCoordSwapLinear (R := ℝ) i j hij
  have hLinv : L.comp L = LinearMap.id := by
    apply LinearMap.ext
    intro x
    funext q
    by_cases hq : q = ji
    · subst q
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      change (if ji = ji then -∑ q, L x q else L x ji) = x ji
      rw [if_pos rfl, sum_stdSimplexFreeCoordSwapLinear]
      simp only [neg_neg]
      congr 1
    · simp [L, stdSimplexFreeCoordSwapLinear, ji, hq]
  have hdet_sq : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp, hLinv, LinearMap.det_id]
  have hdet_abs : |LinearMap.det L| = 1 := by
    have ha : |LinearMap.det L| ^ 2 = 1 := by
      rw [sq_abs]
      nlinarith
    nlinarith [abs_nonneg (LinearMap.det L)]
  have hmapL : Measure.map L volume = volume := by
    have hdet_ne : LinearMap.det L ≠ 0 := by
      intro h
      simp [h] at hdet_abs
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_ne]
    simp [abs_inv, hdet_abs]
  let c : α → ℝ := fun q => if q = ji then 1 else 0
  rw [show stdSimplexFreeCoordSwap i j hij = (fun y => c + y) ∘ L by rfl]
  rw [← Measure.map_map (by fun_prop) (by fun_prop), hmapL]
  exact Measure.IsAddLeftInvariant.map_add_left_eq_self c
theorem stdSimplexMeasureAt_eq (i j : ι) :
    stdSimplexMeasureAt i = stdSimplexMeasureAt j := by
  by_cases hij : i = j
  · subst j
    rfl
  have hswap : Measure.map (fun u : ι → ℝ => u ∘ Equiv.swap i j)
      (stdSimplexMeasureAt i) = stdSimplexMeasureAt i := by
    unfold stdSimplexMeasureAt
    calc
      Measure.map (fun u : ι → ℝ => u ∘ Equiv.swap i j)
          (Measure.map (stdSimplexCoordMap i) volume) =
          Measure.map ((fun u : ι → ℝ => u ∘ Equiv.swap i j) ∘
            stdSimplexCoordMap i) volume :=
        Measure.map_map (by fun_prop) (measurable_stdSimplexCoordMap i)
      _ = Measure.map (stdSimplexCoordMap i ∘ stdSimplexFreeCoordSwap i j hij) volume := by
        rw [stdSimplexCoordMap_comp_freeCoordSwap i j hij]
      _ = Measure.map (stdSimplexCoordMap i)
          (Measure.map (stdSimplexFreeCoordSwap i j hij) volume) :=
        (Measure.map_map (measurable_stdSimplexCoordMap i)
          (continuous_stdSimplexFreeCoordSwap i j hij).measurable).symm
      _ = Measure.map (stdSimplexCoordMap i) volume := by
        rw [map_stdSimplexFreeCoordSwap_volume i j hij]
  exact hswap.symm.trans (stdSimplexMeasureAt_swap i j)
def stdSimplexMeasure :
    Measure (ι → ℝ) := by
  by_cases h : Nonempty ι
  · exact stdSimplexMeasureAt (Classical.choice h)
  · exact 0
theorem stdSimplexMeasure_eq_at [Nonempty ι] (i : ι) :
    stdSimplexMeasure (ι := ι) = stdSimplexMeasureAt i := by
  unfold stdSimplexMeasure
  rw [dif_pos (inferInstance : Nonempty ι)]
  exact stdSimplexMeasureAt_eq _ i
theorem stdSimplexMeasure_restrict_stdSimplex
    [Nonempty ι] (i : ι) :
    (stdSimplexMeasure (ι := ι)).restrict (Convexity.StdSimplex.coordinateSet ℝ ι) =
      Measure.map (stdSimplexCoordMap i)
        (volume.restrict (stdSimplexFreeCoords i)) := by
  rw [stdSimplexMeasure_eq_at i]
  unfold stdSimplexMeasureAt
  rw [Measure.restrict_map
    (measurable_stdSimplexCoordMap i)
    (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet]
  rw [preimage_stdSimplexCoordMap]
@[simp] theorem stdSimplexMeasure_empty [IsEmpty ι] :
    stdSimplexMeasure (ι := ι) = 0 := by
  unfold stdSimplexMeasure
  exact dif_neg (not_nonempty_iff.mpr inferInstance)
instance sigmaFinite_stdSimplexMeasure :
    SigmaFinite (stdSimplexMeasure (ι := ι)) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
      let : IsEmpty ι := h
      rw [stdSimplexMeasure_empty]
      infer_instance
  | inr h =>
      let : Nonempty ι := h
      let i : ι := Classical.choice h
      rw [stdSimplexMeasure_eq_at i]
      unfold stdSimplexMeasureAt
      exact (isClosedEmbedding_stdSimplexCoordMap i).measurableEmbedding.sigmaFinite_map
@[simp] theorem stdSimplexMeasureAt_of_unique [Unique ι] (i : ι) :
    stdSimplexMeasureAt i = dirac (fun _ ↦ (1 : ℝ)) := by
  let : IsEmpty {j : ι // j ≠ i} :=
    ⟨fun j => j.property (Subsingleton.elim _ _)⟩
  unfold stdSimplexMeasureAt
  rw [Measure.volume_pi_eq_dirac]
  rw [Measure.map_dirac' (measurable_stdSimplexCoordMap i)]
  congr 1
  funext j
  have hji : j = i := Subsingleton.elim _ _
  subst j
  simp
instance : IsFiniteMeasure (stdSimplexMeasure.restrict (Convexity.StdSimplex.coordinateSet ℝ ι)) := by
  refine ⟨?_⟩
  cases isEmpty_or_nonempty ι with
  | inl h =>
      let : IsEmpty ι := h
      simp
  | inr h =>
      let : Nonempty ι := h
      let i : ι := Classical.choice h
      rw [stdSimplexMeasure_restrict_stdSimplex i]
      rw [Measure.map_apply (measurable_stdSimplexCoordMap i) MeasurableSet.univ]
      rw [Set.preimage_univ, Measure.restrict_apply_univ]
      have hc : IsCompact (stdSimplexFreeCoords (R := ℝ) i) := by
        rw [← preimage_stdSimplexCoordMap i]
        exact (isClosedEmbedding_stdSimplexCoordMap i).isCompact_preimage
          (Convexity.StdSimplex.isCompact_coordinateSet ℝ ι)
      exact hc.measure_lt_top
end MeasureTheory.Measure
end StdSimplexCoordinateMeasure


