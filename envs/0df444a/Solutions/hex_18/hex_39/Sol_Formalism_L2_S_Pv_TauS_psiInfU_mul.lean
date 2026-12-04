-- Prove2me | solution 1 for Formalism.L2.S.Pv.TauS.psiInfU_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:17:53.233671+00:00
-- url     : https://prove2.me/submissions/b316da41-a46d-4e46-a3dc-719b271c545e

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
import Theorems.hex_c5.hex_83.Thm_Formalism_L2_S_Pv_TauS_psiR_mul
import Theorems.hex_92.hex_ae.Thm_Formalism_L2_S_Pv_TauS_hfe_X
import Theorems.hex_de.hex_78.Thm_Formalism_L2_S_Pv_TauS_hfz_X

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
theorem _root_.solution (u : D.what₂.Word) {s t : X.B.I.Ginf} (hs : s ∈ X.SinfU u) (ht : t ∈ X.SinfU u) :
    X.psiInfU u (s * t) = X.psiInfU u s * X.psiInfU u t := by
  unfold HidaSetting.psiInfU psiInf
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  have h1 : uMat ((s * t) v) = uMat (s v) * uMat (t v) := rfl
  rw [h1]
  exact psiR_mul (X.B.I.ε v) X.B.g (hfe_X X v) (hfz_X X u v) (hs v) (ht v)
end Formalism.L2.S.Pv.TauS
