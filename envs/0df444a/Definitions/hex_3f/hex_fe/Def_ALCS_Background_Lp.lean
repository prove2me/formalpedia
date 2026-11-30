-- Prove2me | Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
-- name    : ALCS_Background_Lp
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T19:53:54.91627+00:00
-- url     : https://prove2.me/theorems/3ffe2753-cdd1-4b1c-bf28-1b13e196087d
-- title:
--   Lp
-- statement:
--   Definitions and structural lemmas for Lp, from Frederic Marbach (frederic-marbach/alcs; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Continuity of solutions to abstract linear control systems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {U : Type*}
noncomputable abbrev muPlus : Measure ℝ := volume.restrict (Set.Ici 0)
noncomputable def concat (τ : ℝ) (u v : ℝ → U) : ℝ → U :=
  fun s => if s < τ then u s else v (s - τ)
namespace ALCS
variable [NormedAddCommGroup U]
noncomputable def zeroExt (f : ℝ → U) : ℝ → U := (Set.Ici (0 : ℝ)).indicator f
section General
variable {p : ℝ≥0∞}
lemma memLp_zeroExt (u : Lp U p muPlus) : MemLp (zeroExt ⇑u) p volume :=
  (memLp_indicator_iff_restrict measurableSet_Ici).2 (Lp.memLp u)
lemma memLp_zeroExt_comp (u : Lp U p muPlus) {φ : ℝ → ℝ}
    (hφ : MeasurePreserving φ volume volume) : MemLp (zeroExt ⇑u ∘ φ) p muPlus :=
  ((memLp_zeroExt u).comp_measurePreserving hφ).mono_measure Measure.restrict_le_self
noncomputable def shiftLeft (a : ℝ) (u : Lp U p muPlus) : Lp U p muPlus :=
  (memLp_zeroExt_comp u (measurePreserving_add_left volume a)).toLp
    (zeroExt ⇑u ∘ fun s => a + s)
noncomputable def truncate (τ : ℝ) (u : Lp U p muPlus) : Lp U p muPlus :=
  ((Lp.memLp u).indicator measurableSet_Iio).toLp ((Set.Iio τ).indicator ⇑u)
noncomputable def translation : C(ℝ, C(ℝ, ℝ)) :=
  ContinuousMap.curry ⟨fun q : ℝ × ℝ => q.1 + q.2, continuous_fst.add continuous_snd⟩
lemma translation_apply (a s : ℝ) : translation a s = a + s := by
  simp [translation]
lemma measurePreserving_translation (a : ℝ) :
    MeasurePreserving (translation a) volume volume := by
  have h : ⇑(translation a) = fun s => a + s := funext (translation_apply a)
  rw [h]
  exact measurePreserving_add_left volume a
noncomputable def zeroExtLp (u : Lp U p muPlus) : Lp U p (volume : Measure ℝ) :=
  (memLp_zeroExt u).toLp (zeroExt ⇑u)
noncomputable def translateLp (u : Lp U p muPlus) (a : ℝ) : Lp U p (volume : Measure ℝ) :=
  Lp.compMeasurePreserving (translation a) (measurePreserving_translation a) (zeroExtLp u)
end General
section Infinity
end Infinity
end ALCS


