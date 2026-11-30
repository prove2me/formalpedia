-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.bdyL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:49.955732+00:00
-- url     : https://prove2.me/submissions/0b780e08-e9cd-488c-aab0-2825a62c759d

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_6b.hex_d4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugSurjPf
import Theorems.hex_f8.hex_26.Thm_LateralTheory_CohomologicalPurity_TubeCut_altSum
import Theorems.hex_49.hex_06.Thm_LateralTheory_CohomologicalPurity_TubeCut_dL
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (Y : PSh) (n : ℕ) (T : Scheme.{0}ᵒᵖ) (x : ((((chainsP R).obj (disc.obj Y)).X (n + 1)).obj T))
    (hx : Cyc ((chainsP R).obj (disc.obj Y)) (n + 1) T x) : Bdy ((chainsP R).obj (disc.obj Y)) (n + 1) T x := by
  by_cases h : Even (n + 1)
  · have h0 := hx n
    rw [dL, altSum, if_neg (by simpa [Nat.even_add_one] using h)] at h0
    simp only [one_smul] at h0
    exact ⟨0, by rw [map_zero]; exact h0.symm⟩
  · refine ⟨x, ?_⟩
    have e := dL (R := R) Y (n + 1) T x
    rw [altSum, if_neg h] at e
    exact e.trans (one_smul ℤ _)
end LateralTheory.CohomologicalPurity.TubeCut
