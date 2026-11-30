-- Prove2me | solution 1 for Nikodym.LowerBound.gridJets_restriction_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:15:10.834563+00:00
-- url     : https://prove2.me/submissions/81a318db-b33c-4ae8-8d7d-dfd1720e7048

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Theorems.hex_c4.hex_6c.Thm_Nikodym_LowerBound_gridJetsLinearMap_mk
import Theorems.hex_bd.hex_4e.Thm_Nikodym_LowerBound_exists_grid_jets_eq_liftPt
import Theorems.hex_8c.hex_3d.Thm_Nikodym_LowerBound_gridIdeal_pow_le_jetIdeal
import Theorems.hex_99.hex_8c.Thm_Nikodym_LowerBound_exists_bounded_rep
import Theorems.hex_e9.hex_5e.Thm_Nikodym_LowerBound_gridPoly_monic
import Theorems.hex_08.hex_2d.Thm_Nikodym_LowerBound_jetsLinearMap_apply
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_8d.hex_f0.Thm_Nikodym_LowerBound_mk_mem_restrictionSpace
import Theorems.hex_a3.hex_4b.Thm_Nikodym_LowerBound_natDegree_gridPoly
attribute [local simp] Nikodym.LowerBound.jetsLinearMap_apply
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk


attribute [local simp] Nikodym.LowerBound.gridJetsLinearMap_mk

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)
namespace Nikodym.LowerBound
theorem _root_.solution (w : ∀ x : Fin d → F, JetSpace I (liftPt x) r) :
    ∃ v ∈ restrictionSpace I (Fintype.card F * (r - 1) + d * (Fintype.card F - 1)),
      gridJetsLinearMap I r v = w := by
  obtain ⟨f, hf⟩ := exists_grid_jets_eq_liftPt I r w
  obtain ⟨f', hf', hmem⟩ := exists_bounded_rep (g := fun _ ↦ gridPoly F K)
    (fun _ ↦ gridPoly_monic F K) (fun _ ↦ natDegree_gridPoly F K) Fintype.card_pos r f
  refine ⟨Ideal.Quotient.mk I f', mk_mem_restrictionSpace hf', ?_⟩
  funext x
  rw [gridJetsLinearMap_mk, ← hf x]
  exact (Ideal.Quotient.eq.mpr (gridIdeal_pow_le_jetIdeal I r x hmem)).symm
end Nikodym.LowerBound
