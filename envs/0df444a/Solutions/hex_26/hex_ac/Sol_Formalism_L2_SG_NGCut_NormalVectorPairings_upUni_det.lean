-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.upUni_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:28.452381+00:00
-- url     : https://prove2.me/submissions/a934dd03-9358-4c99-9921-78ed09932aea

import Mathlib
import Definitions.hex_cd.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LemmaG3OfCoefficients
import Definitions.hex_ca.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FlagOfUpUni
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Module Matrix
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {K : Type*} [Field K] {N : ℕ}
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution {A : Matrix (Fin N) (Fin N) K} (h : IsUpUni A) : A.det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · exact Finset.prod_eq_one fun i _ => (h i i).2 rfl
  · intro i j hij
    exact (h i j).1 hij
end Formalism.L2.SG.NGCut.NormalVectorPairings
