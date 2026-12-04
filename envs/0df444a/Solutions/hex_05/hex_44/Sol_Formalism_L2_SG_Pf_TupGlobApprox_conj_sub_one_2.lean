-- Prove2me | solution 2 for Formalism.L2.SG.Pf.TupGlobApprox.conj_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:49:56.236478+00:00
-- url     : https://prove2.me/submissions/56cc6296-f41c-44e0-ba0a-ad67b4138131

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
import Theorems.hex_e0.hex_a7.Thm_Formalism_L2_SG_Pf_TupGlobApprox_conj_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount
variable {K : Type*} [CommRing K] {I : Subring K} {n : ℕ}
namespace Formalism.L2.SG.Pf.TupGlobApprox
theorem _root_.solution {P P' X : Matrix (Fin n) (Fin n) K} (hPP : P * P' = 1) : P * (P' * X * P - 1) * P' = X - 1 := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP, conj_eq hPP]
end Formalism.L2.SG.Pf.TupGlobApprox
