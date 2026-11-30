-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.pull_matLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:27:51.951435+00:00
-- url     : https://prove2.me/submissions/e9214bae-6a30-4082-82cb-68c46bbe8c79

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_61.hex_9f.Thm_GlobalTheory_MatrixBundle_pull_pairCls
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.MatrixBundle
open CechPic
variable {S : Scheme.{0}} {A G : Over S} {n : ℕ}
variable [GrpObj A] [IsCommMonObj A] [GrpObj G] {P : LB (A ⊗ A).left} (hP : P.IsLB) {pr : Fin n → (G ⟶ A)}
  {W : Matrix (Fin n) (Fin n) ℤ}
omit [GrpObj G]
namespace GlobalTheory.MatrixBundle
theorem _root_.solution (h : (matLB P pr W).IsLB) {T : Over S} (x : T ⟶ G) :
    pull x.left (cls _ h) = form (pairCls (cls P hP)) W (coord pr x) (coord pr x) := by
  rw [cls_linComb hP, map_sum]
  refine Finset.sum_congr rfl fun uv _ => ?_
  rw [map_zsmul]
  exact congrArg (W uv.1 uv.2 • ·) (pull_pairCls _ x _ _)
end GlobalTheory.MatrixBundle
