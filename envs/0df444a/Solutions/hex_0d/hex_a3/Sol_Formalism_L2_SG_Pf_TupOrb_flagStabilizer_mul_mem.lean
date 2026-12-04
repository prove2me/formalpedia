-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupOrb.flagStabilizer_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:16:49.459556+00:00
-- url     : https://prove2.me/submissions/0871cd2c-fa9d-43d3-b1ae-b6a911794c73

import Mathlib
import Definitions.hex_71.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RepAtTup
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
import Theorems.hex_ec.hex_cf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_mul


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
theorem _root_.solution {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {Λ : Submodule (𝓞 D.host.E) (VS D).V}
    {n k : (VS D).V ≃ₗ[D.host.E] (VS D).V} (h : n ∈ CntLocal.N0 F0 Λ) (h' : k ∈ CntLocal.N0 F0 Λ) :
    n * k ∈ CntLocal.N0 F0 Λ := by
  obtain ⟨hN, he, hz⟩ := h
  obtain ⟨hN', he', hz'⟩ := h'
  refine ⟨PI.DCRelEquiv.UnitaryGroupMassFormula.nlam_mul hN hN', fun a => ?_, ?_⟩
  · show n (k _) = _
    rw [he', he]
  · show n (k _) = _
    rw [hz', hz]
end Formalism.L2.SG.Pf.TupOrb
