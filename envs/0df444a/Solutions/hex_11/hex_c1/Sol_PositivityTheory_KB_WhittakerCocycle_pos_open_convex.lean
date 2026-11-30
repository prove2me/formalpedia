-- Prove2me | solution 1 for PositivityTheory.KB.WhittakerCocycle.pos_open_convex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:32:41.668289+00:00
-- url     : https://prove2.me/submissions/33b3de63-f1db-4b6d-9706-3ce6ef38bfa4

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_b7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PosDefOfSphere
import Theorems.hex_b8.hex_5e.Thm_PositivityTheory_KB_WhittakerCocycle_isOpen_posW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution (L : Type) [Field L] [NumberField L] (N : ℕ) :
    IsOpen (Pos L N) ∧ Convex ℝ (Pos L N) := by
  refine ⟨?_, ?_⟩
  · have : Pos L N = ⋂ w, {h : HS L N | (mat h w).PosDef} := by
      ext h
      simp [Pos]
    rw [this]
    exact isOpen_iInter_of_finite fun w => isOpen_posW w
  · intro x hx y hy a b ha hb hab w
    show (mat (a • x + b • y) w).PosDef
    rw [mat_add, mat_smul, mat_smul]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      subst hab
      simpa using hy w
    · exact ((hx w).smul ha').add_posSemidef ((hy w).posSemidef.smul hb)
end PositivityTheory.KB.WhittakerCocycle
