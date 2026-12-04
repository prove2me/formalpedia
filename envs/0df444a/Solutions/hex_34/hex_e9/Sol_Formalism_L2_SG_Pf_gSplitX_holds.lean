-- Prove2me | solution 1 for Formalism.L2.SG.Pf.gSplitX_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:40:01.625074+00:00
-- url     : https://prove2.me/submissions/614377e2-abbc-4fb5-aa21-78415df8f2db

import Mathlib
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_b2.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfA
import Definitions.hex_70.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfB
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
import Definitions.hex_e5.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedFinal
import Theorems.hex_5b.hex_1a.Thm_Formalism_L2_SG_Pf_gResCard_holds
import Theorems.hex_6b.hex_97.Thm_Formalism_L2_SG_Pf_split_at_g
import Theorems.hex_fe.hex_69.Thm_Formalism_L2_SG_TypedSets_mem_typSet
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : Formalism.L2.SG.LocVol.GSplitX X := by
  intro p
  have hg0 : D.host.g 0 ≠ 0 := (D.host.g_prime 0).ne_zero
  have hg1 : D.host.g 1 ≠ 0 := (D.host.g_prime 1).ne_zero
  have hty := (Formalism.L2.SG.TypedSets.mem_typSet X.B.I.F _ _ hg0 hg1 p.1).1 p.2
  have hg : ((X.B.g : ℕ) : 𝓞 X.B.I.F) ∈ p.1.asIdeal := by
    rw [X.g_eq, Nat.cast_mul]
    rcases hty with h | h
    · exact Ideal.mul_mem_right _ _ h
    · exact Ideal.mul_mem_left _ _ h
  refine ⟨?_, ?_⟩
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    unfold Formalism.L2.SG.LocVol.gAt
    split_ifs with h0
    · exact gResCard_holds X p.1 0 h0
    · exact gResCard_holds X p.1 1 (hty.resolve_left h0)
  · unfold Formalism.L2.SG.LocVol.etaV
    rw [if_pos (split_at_g X p.1 hg)]
end Formalism.L2.SG.Pf
