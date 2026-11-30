-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.inf_map_mul_colon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:15:15.146514+00:00
-- url     : https://prove2.me/submissions/326292cf-afcf-44e6-8ef4-24c80d675bc7

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution (I : Ideal (MRingOver F ι)) (g : MRingOver F ι)
    (A B : Submodule F (MRingOver F ι)) (hB : B.map (LinearMap.mulLeft F g) ≤ A) :
    (A ⊓ I.restrictScalars F) ⊓ B.map (LinearMap.mulLeft F g) =
      (B ⊓ (I.colon {g}).restrictScalars F).map (LinearMap.mulLeft F g) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy2
    have hyI := (Submodule.mem_inf.mp hy1).2
    refine Submodule.mem_map.mpr ⟨b, Submodule.mem_inf.mpr ⟨hb, ?_⟩, rfl⟩
    rw [Submodule.restrictScalars_mem, LinearMap.mulLeft_apply] at hyI
    rw [Submodule.restrictScalars_mem, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    exact hyI
  · intro y hy
    obtain ⟨b, hbc', rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨hb, hbc⟩ := Submodule.mem_inf.mp hbc'
    refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨hB (Submodule.mem_map_of_mem hb), ?_⟩,
      Submodule.mem_map_of_mem hb⟩
    rw [Submodule.restrictScalars_mem, Submodule.mem_colon_singleton, smul_eq_mul] at hbc
    rw [Submodule.restrictScalars_mem, LinearMap.mulLeft_apply, mul_comm]
    exact hbc
end ReciprocityTheory.ChartRestriction.G.AI.I1
