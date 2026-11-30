-- Prove2me | solution 1 for Nikodym.LowerBound.map_dehomEquiv_comap_homogenization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:04:19.315129+00:00
-- url     : https://prove2.me/submissions/356c0f14-ef9f-47b7-9adc-7ff2507f32b0

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Theorems.hex_78.hex_ea.Thm_Nikodym_LowerBound_homogenizeTo_mem_homogenization_iff
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
namespace Nikodym.LowerBound
theorem _root_.solution (t : ℕ) :
    (((homogenization I).restrictScalars K).comap
        (homogeneousSubmodule (Fin (d + 1)) K t).subtype).map (dehomEquiv t).toLinearMap =
      (I.restrictScalars K).comap (restrictTotalDegree (Fin d) K t).subtype := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext F
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.subtype_apply,
    LinearEquiv.coe_coe, coe_dehomEquiv_symm_apply]
  exact homogenizeTo_mem_homogenization_iff (mem_restrictTotalDegree_iff.mp F.2) I
end Nikodym.LowerBound
