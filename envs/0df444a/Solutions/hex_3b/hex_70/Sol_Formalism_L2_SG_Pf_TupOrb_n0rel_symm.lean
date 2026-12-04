-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupOrb.n0rel_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:06:28.495237+00:00
-- url     : https://prove2.me/submissions/a4e32fbc-9928-4c7a-8f17-1bd85f9524f6

import Mathlib
import Definitions.hex_71.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RepAtTup
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
import Theorems.hex_61.hex_45.Thm_Formalism_L2_SG_Pf_TupOrb_flagStabilizer_inv_mem
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOrb
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.TupOrb
theorem _root_.solution {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {Λ : Submodule (𝓞 D.host.E) (VS D).V}
    {F' F'' : LFlag (VS D) D.R.rS T'} (h : CntLocal.NilradicalFlagMoved F0 Λ F' F'') : CntLocal.NilradicalFlagMoved F0 Λ F'' F' := by
  obtain ⟨n, hn, he, hz⟩ := h
  refine ⟨n⁻¹, flagStabilizer_inv_mem hn, fun a => ?_, ?_⟩
  · show n.symm _ = _
    rw [LinearEquiv.symm_apply_eq]
    exact (he a).symm
  · show n.symm _ = _
    rw [LinearEquiv.symm_apply_eq]
    exact hz.symm
end Formalism.L2.SG.Pf.TupOrb
