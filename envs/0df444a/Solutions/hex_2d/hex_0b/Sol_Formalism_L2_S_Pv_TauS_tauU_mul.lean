-- Prove2me | solution 1 for Formalism.L2.S.Pv.TauS.tauU_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:51:05.949851+00:00
-- url     : https://prove2.me/submissions/10c7c9d6-01cc-4b8f-9f7a-ce72da41bd69

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
import Theorems.hex_18.hex_39.Thm_Formalism_L2_S_Pv_TauS_psiInfU_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.TauS
open Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.S.Pv.TauS
theorem _root_.solution (u : D.what₂.Word) : ∀ s ∈ X.SinfU u, ∀ t ∈ X.SinfU u,
    Formalism.L2.SG.RealObj.EnergyInst.tauU X u (s * t) =
      Formalism.L2.SG.RealObj.EnergyInst.tauU X u s * Formalism.L2.SG.RealObj.EnergyInst.tauU X u t := by
  intro s hs t ht
  unfold Formalism.L2.SG.RealObj.EnergyInst.tauU
  rw [psiInfU_mul X u hs ht, (X.piU_rep u).2.1 s hs t ht, smul_mul_smul_comm]
end Formalism.L2.S.Pv.TauS
