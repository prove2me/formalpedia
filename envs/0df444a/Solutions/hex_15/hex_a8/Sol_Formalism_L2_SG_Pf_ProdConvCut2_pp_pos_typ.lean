-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdConvCut2.pp_pos_typ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:10:45.379583+00:00
-- url     : https://prove2.me/submissions/07a16c7c-cf5f-41f3-a970-260e822017ff

import Mathlib
import Definitions.hex_03.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocalFactorsPosTypicalGeneral
import Definitions.hex_24.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdFull
import Definitions.hex_55.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_ParabolicVolume
import Definitions.hex_fb.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PpPosTypGen
import Theorems.hex_37.hex_24.Thm_Formalism_L2_SG_Pf_ProdConvCut2_pp_pos_typ_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdConvCut2
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcVal
  Formalism.L2.SG.Pf.NcVal.VolOrdW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.ProdConvCut2
theorem _root_.solution {D : D7} (T : Formalism.L2.SG.SpectralTiesReal.STies D) (u u' : D.what₂.Word) (v : PlX T.X) (hv : TypAt T.X v)
    (l : Fin (D.R.rS + 1)) : 0 < PPX T.X u u' T.ψ l v :=
  pp_pos_typ_gen T.X T.hb T.ψ T.ψ_char T.ψ_std u u' v hv l
end Formalism.L2.SG.Pf.ProdConvCut2
