-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.tauOne_of_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:20:46.260553+00:00
-- url     : https://prove2.me/submissions/3634bb10-381e-44bb-8f10-9f917a46e629

import Definitions.hex_38.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountP
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_79.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
import Theorems.hex_a3.hex_b5.Thm_Formalism_L2_SG_Pf_PCount_tauOne_of_vector
import Theorems.hex_49.hex_a2.Thm_Formalism_L2_SG_Pf_PCount_vcTied_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
variable {Zd u u' F0 what₂}
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution (hX : CtxP u u' F0 what₂ → XiTyped Zd u u' F0 what₂) (hU : UInt D) : TauOneReduction Zd u u' F0 what₂ :=
  tauOne_of_vector fun h => vcTied_of (hX h) hU
end Formalism.L2.SG.Pf.PCount
