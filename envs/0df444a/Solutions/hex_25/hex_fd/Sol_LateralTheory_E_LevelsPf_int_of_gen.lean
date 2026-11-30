-- Prove2me | solution 1 for LateralTheory.E.LevelsPf.int_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:08:37.293443+00:00
-- url     : https://prove2.me/submissions/fe783b3b-3964-43d7-9779-6f02ef954a40

import Definitions.hex_8a.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_CechLevels_CechLevelsOf
import Definitions.hex_15.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_LevelsOfGen
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LevelsPf
open LateralTheory.E.CechLevelsPf
namespace LateralTheory.E.LevelsPf
theorem _root_.solution {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] (φ : A →+* A') (hφ : φ.IsIntegral)
    (χ : A →+* B) {ι : Type} (l : ι → (A' →+* B)) (hl : ∀ i, (l i).comp φ = χ)
    (hc : Subring.closure (⋃ i, Set.range (l i)) = ⊤) : χ.IsIntegral := by
  let _ := χ.toAlgebra
  have hle : Subring.closure (⋃ i, Set.range (l i)) ≤ (integralClosure A B).toSubring := by
    rw [Subring.closure_le]
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨i, y, rfl⟩ := hx
    obtain ⟨p, hm, hp⟩ := hφ y
    refine ⟨p, hm, ?_⟩
    show Polynomial.eval₂ χ (l i y) p = 0
    rw [← hl i, ← Polynomial.hom_eval₂, hp, map_zero]
  intro b
  have : b ∈ (integralClosure A B).toSubring := hle (hc ▸ Subring.mem_top b)
  exact this
end LateralTheory.E.LevelsPf
