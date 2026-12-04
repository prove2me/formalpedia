-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.loUni_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:09:46.941779+00:00
-- url     : https://prove2.me/submissions/41bc3737-b6f2-4a97-949d-1a40b633acd5

import Mathlib
import Definitions.hex_cd.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LemmaG3OfCoefficients
import Definitions.hex_ca.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FlagOfUpUni
import Theorems.hex_2c.hex_62.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_upUni_mul
import Theorems.hex_79.hex_5a.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_loUni_iff_ct
import Theorems.hex_60.hex_46.Thm_Formalism_FourierDecayAlt_P_K_upUni_mul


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
theorem _root_.solution {A B : Matrix (Fin N) (Fin N) K} [StarRing K] (hA : IsLoUni A) (hB : IsLoUni B) :
    IsLoUni (A * B) := by
  rw [loUni_iff_ct, conjTranspose_mul]
  exact upUni_mul (loUni_iff_ct.1 hB) (loUni_iff_ct.1 hA)
end Formalism.L2.SG.NGCut.NormalVectorPairings
