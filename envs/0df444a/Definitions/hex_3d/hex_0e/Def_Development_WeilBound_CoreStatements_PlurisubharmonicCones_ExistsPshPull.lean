-- Prove2me | Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:03:43.194994+00:00
-- url     : https://prove2.me/theorems/3d0edfa1-2611-5b1d-8083-dc2dd53f8425
-- title:
--   Exists Psh Pull
-- statement:
--   Definitions and structural lemmas for Exists Psh Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Theorems.hex_f0.hex_f2.Thm_ReciprocityTheory_AnForm_M_holoOn_add
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
noncomputable section
namespace LevelTowerAlt.Comparison₂
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
variable {e e' : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {A : FinHolAtlas e X} {A' : FinHolAtlas e' Z}
theorem holo_cont {U : Set X} {g : X → ℂ} (h : A.HoloOn U g) {x : X} (hx : x ∈ U) : ContinuousAt g x := by
  obtain ⟨j, hj⟩ := A.cover x
  have hc := (h j _ ⟨(A.chart j).map_source hj, by rwa [Set.mem_preimage, (A.chart j).left_inv hj]⟩).continuousAt
  refine (hc.comp ((A.chart j).continuousAt hj)).congr ?_
  filter_upwards [(A.chart j).open_source.mem_nhds hj] with y hy
  simp [(A.chart j).left_inv hy]
def LocRe (A : FinHolAtlas e X) (u : X → ℝ) (x : X) : Prop :=
  ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ G : X → ℂ, A.HoloOn V G ∧ ∀ y ∈ V, u y = (G y).re
theorem LocRe.add {u u' : X → ℝ} {x : X} (h : LocRe A u x) (h' : LocRe A u' x) : LocRe A (fun y => u y + u' y) x := by
  obtain ⟨V, hV, hx, G, hG, h⟩ := h
  obtain ⟨V', hV', hx', G', hG', h'⟩ := h'
  exact ⟨V ∩ V', hV.inter hV', ⟨hx, hx'⟩, _, holoOn_add A hG hG', fun y hy => by simp [h y hy.1, h' y hy.2]⟩
theorem LocRe.log {U : Set X} (hU : IsOpen U) {f : X → ℂ} (hf : A.HoloOn U f) {x : X} (hx : x ∈ U) (h0 : f x ≠ 0) :
    LocRe A (fun y => Real.log ‖f y‖) x := by
  have hc : ContinuousOn (fun y => f y / f x) U := fun y hy => ((holo_cont hf hy).div_const _).continuousWithinAt
  refine ⟨U ∩ (fun y => f y / f x) ⁻¹' Complex.slitPlane, hc.isOpen_inter_preimage hU Complex.isOpen_slitPlane,
    ⟨hx, by simp [div_self h0]⟩, fun y => Complex.log (f y / f x) + (Real.log ‖f x‖ : ℝ), fun j y hy => ?_, fun y hy => ?_⟩
  · exact (((hf j y ⟨hy.1, hy.2.1⟩).div_const (c := f x)).clog hy.2.2).add analyticAt_const
  · have h1 : f y ≠ 0 := fun h => by simpa [h] using hy.2
    simp [Complex.log_re, Real.log_div, h1, h0]
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
end LevelTowerAlt.Comparison₂


