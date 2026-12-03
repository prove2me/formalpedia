-- Prove2me | solution 1 for GlobalTheory.BasicOpenLocalExtension.iSup_basicOpen_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:06:57.172349+00:00
-- url     : https://prove2.me/submissions/2dbdcee7-8cea-402a-a8e6-65a148856519

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.BasicOpenLocalExtension
theorem _root_.solution (R : Type) [CommRing R] (N : ℕ) :
    ⨆ n, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X n) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun n ↦ ⟨1, MvPolynomial.isHomogeneous_X R n⟩) ?_
  refine top_le_iff.1 fun p _ ↦ ?_
  induction p using MvPolynomial.induction_on with
  | C r =>
    exact Subalgebra.algebraMap_mem _
      (⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩ :
        MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0)
  | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
  | mul_X p n hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨n, rfl⟩)
end GlobalTheory.BasicOpenLocalExtension
