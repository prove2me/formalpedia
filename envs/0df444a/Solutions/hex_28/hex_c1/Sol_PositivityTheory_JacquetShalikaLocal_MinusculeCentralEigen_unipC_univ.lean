-- Prove2me | solution 1 for PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen.unipC_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:52:36.449909+00:00
-- url     : https://prove2.me/submissions/784de9a2-068f-4f63-8560-f567eb6a1fd1

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_a7.hex_ad.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_MinusculeCentralEigen
import Theorems.hex_7b.hex_80.Thm_GroundTheory_Automorphic_Spherical_coe_unipC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical HeckeAlgebra
open scoped ValuativeRel Pointwise
open PositivityTheory PositivityTheory.JacquetShalikaLocal
open PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
theorem _root_.solution (c : Pairs (Finset.univ : Finset (Fin n)) → 𝓀[F]) :
    unipC (F := F) Finset.univ c = 1 := by
  refine Units.ext ?_
  rw [coe_unipC, Units.val_one]
  have : cMat (F := F) (Finset.univ : Finset (Fin n)) c = 0 := by
    ext i j
    rw [cMat_apply_of_not c (fun h => h.2.1 (Finset.mem_univ _)), Matrix.zero_apply]
  rw [this, add_zero]
end PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
