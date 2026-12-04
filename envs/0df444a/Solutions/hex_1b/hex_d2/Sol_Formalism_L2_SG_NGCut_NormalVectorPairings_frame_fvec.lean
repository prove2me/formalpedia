-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.frame_fvec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:24:10.535329+00:00
-- url     : https://prove2.me/submissions/da697d8a-ac2d-4f59-901f-aa8e0b65b323

import Mathlib
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UUEEqAsp
import Definitions.hex_3a.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrameZEqLinZu
import Theorems.hex_e9.hex_ad.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_fvec_mapFlag
import Theorems.hex_c7.hex_df.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_mapLF_fl
import Theorems.hex_f4.hex_16.Thm_Formalism_L2_SG_Pf_fvec_mapFlag
import Theorems.hex_47.hex_a3.Thm_Formalism_L2_SG_Saturated_fvec_mapFlag
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.TermOp
set_option maxHeartbeats 800000
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Full X) {u u' : D.what₂.Word}
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution (t : TauC Y u u') (b : Fin (D.R.rS + 1)) : t.frame.fl.fvec b = t.lin ((X.Fu u').fvec b) := by
  have hγ : t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t.rep.2.2.1
  show (mapLF t.lin (lf D (X.Fu u'))).fl.fvec b = _
  rw [mapLF_fl hγ, fvec_mapFlag]
end Formalism.L2.SG.NGCut.NormalVectorPairings
