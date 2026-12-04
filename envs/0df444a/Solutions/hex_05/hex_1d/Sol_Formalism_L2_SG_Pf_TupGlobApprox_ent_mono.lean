-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupGlobApprox.ent_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:00:53.140513+00:00
-- url     : https://prove2.me/submissions/dfca6e80-c6de-4cc3-a059-d488402a5125

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
import Theorems.hex_52.hex_1a.Thm_Formalism_L2_SG_Pf_TupGlobApprox_lat_mono
import Theorems.hex_5a.hex_3d.Thm_Formalism_FourierDecayAlt_P_A6x4_lat_mono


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
variable {K : Type*} [CommRing K] (I : Subring K)
variable {I}
variable {n : ℕ}
namespace Formalism.L2.SG.Pf.TupGlobApprox
theorem _root_.solution {t c : K} (ht : t ∈ I) {X : Matrix (Fin n) (Fin n) K} (hX : EntIn (lat I (t * c)) X) :
    EntIn (lat I c) X := fun i j => lat_mono ht (hX i j)
end Formalism.L2.SG.Pf.TupGlobApprox
