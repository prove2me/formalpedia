-- Prove2me | solution 1 for Formalism.L2.SG.GramJoint.gtermJoint_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:49:25.309635+00:00
-- url     : https://prove2.me/submissions/7f0fe752-6ba0-4c82-b614-d157bf1c458a

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Theorems.hex_5f.hex_14.Thm_Formalism_L2_SG_GramJoint_gramIndep
import Theorems.hex_68.hex_8a.Thm_Formalism_L2_SG_GramJoint_dNeZeroAt_of
import Theorems.hex_56.hex_b4.Thm_Formalism_L2_SG_GramJoint_sig_hS
import Theorems.hex_89.hex_80.Thm_Formalism_L2_SG_GramJoint_Tu_pos
import Theorems.hex_58.hex_47.Thm_Formalism_L2_SG_GramJoint_gval_ne_zero
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GramJoint
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat
namespace Formalism.L2.SG.GramJoint
theorem _root_.solution (h : GNonnegAt) (D : D7) : GtermJoint D := by
  intro X u u' t hG
  haveI : NumberField.IsCMField D.host.E := D.host.isCMField_hostE
  have hG' := gval_ne_zero D X t hG
  have hτ : ∀ a : D.host.E, D.host.φ₀ (star a) = starRingEnd ℂ (D.host.φ₀ a) := by
    intro a
    first
      | exact NumberField.IsCMField.complexEmbedding_complexConj D.host.φ₀ a
      | exact (NumberField.IsCMField.complexEmbedding_complexConj (K := D.host.E) D.host.φ₀ a)
  refine ⟨?_, ?_⟩
  · exact dNeZeroAt_of h D.host.E (hS D) D.host.φ₀ hτ (D.sp.Y_sig 0) D.R.rS (Tu D u) (Tu D u') (sig_hS D _)
      (Tu_pos D u) (Tu_pos D u') (X.fl t).fl (X.fl' t).fl hG'
  · exact (gramIndep D.host.E (hS D) D.R.rS _ _ (X.fl t).fl (X.fl' t).fl hG').2
end Formalism.L2.SG.GramJoint
