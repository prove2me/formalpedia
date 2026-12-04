-- Prove2me | solution 2 for Formalism.L2.SG.Pf.TupGlobApprox.lat_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:51:52.670493+00:00
-- url     : https://prove2.me/submissions/acf163da-f515-4cca-8bfb-43a0b4dd3818

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
import Theorems.hex_e3.hex_f0.Thm_Formalism_L2_SG_Pf_TupGlobApprox_lat_mul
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
namespace Formalism.L2.SG.Pf.TupGlobApprox
theorem _root_.solution {c : K} (hc : c ∈ I) : ∀ x ∈ lat I c, ∀ y ∈ lat I c, x * y ∈ lat I c :=
  fun _ hx _ hy => lat_mono hc (lat_mul hx hy)
end Formalism.L2.SG.Pf.TupGlobApprox
