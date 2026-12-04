-- Prove2me | solution 1 for GlobalTheory.KerJ.unUnit_of_mtType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:18:47.109999+00:00
-- url     : https://prove2.me/submissions/bec73db3-a3d9-476f-a927-f25819ddaae3

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_5b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NrmIdNonneg
import Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
import Definitions.hex_a0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelBasisDeterminantAbsAtPlaceStatement
import Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RhoThreeOfOfDeterminantCharacterFiniteOrderTypeStatement
import Definitions.hex_00.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntryUnramifiedUnit
import Theorems.hex_cc.hex_d2.Thm_Formalism_MainNotions_GL3Columns_KFTie_norm_un
import Theorems.hex_5f.hex_e0.Thm_Formalism_MainNotions_GL3Columns_KFTie_unUnit_of
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1a.hex_c3.Thm_GlobalTheory_KerJ_CharVal_brRho_holds
import Theorems.hex_88.hex_fa.Thm_GlobalTheory_T_kernelBasis_determinant_abs_at_place
import Theorems.hex_fb.hex_d4.Thm_GlobalTheory_T_rhoThreeOf_of_determinantCharacterFiniteOrderType


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Host GlobalTheory.KerJ NumberField Classical
open GlobalTheory GlobalTheory.KerJ
namespace GlobalTheory.KerJ
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), (∀ u μ, MtType u (t.O u μ).mt) → t.ent.UnUnit := by
  intro D L hT Gi Gl K Y cX ex t hm u μ w hw i hi c c'
  have h3 := GlobalTheory.T.rhoThreeOf_of_determinantCharacterFiniteOrderType D u (D.chTw u μ) _ (hm u μ)
  have hb := CharVal.brRho_holds D _ _ h3
  rw [t.kf_un u μ w hw i hi c c']
  exact (t.kf u μ w hw).norm_un ((t.kf u μ w hw).unUnit_of t.idl t.idl_ok hb (GlobalTheory.T.kernelBasis_determinant_abs_at_place _ _ _ _ _ _ _ _ _)) hi c c'
end GlobalTheory.KerJ
