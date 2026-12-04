-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyConvJ.qics_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:12:06.186565+00:00
-- url     : https://prove2.me/submissions/31febaa8-2358-407c-9dc9-5cfab850a2a2

import Mathlib
import Definitions.hex_45.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MeasurableSetNotUH
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
import Definitions.hex_0c.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SsetOfSloc
import Theorems.hex_e3.hex_7c.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_qics_e
import Theorems.hex_a4.hex_ac.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_bvec_supSub
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.RealObj.EnergyIntLoc Formalism.QuantumDeterminants
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.RealObj.EnergyConvJ
theorem _root_.solution (C : Choice X θ) (τ : D.what₂.Tau) (a : ℕ) (w : Fin X.B.I.n → ℂ)
    (hw : w ∈ spanLt (fun b => rv X.B.I (vOf X τ) (X.eR b)) a) :
    Qics C τ *ᵥ w ∈ Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.supSub D.R.k D.R.rS a := by
  have hle : spanLt (fun b => rv X.B.I (vOf X τ) (X.eR b)) a ≤
      (Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.supSub D.R.k D.R.rS a).comap (Matrix.mulVecLin (Qics C τ)) := by
    delta spanLt
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    show Matrix.mulVecLin (Qics C τ) (rv X.B.I (vOf X τ) (X.eR b)) ∈ Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.supSub D.R.k D.R.rS a
    rw [Matrix.mulVecLin_apply, qics_e C τ b]
    exact Submodule.smul_mem _ _ (bvec_supSub a b hb)
  have := hle hw
  rwa [Submodule.mem_comap, Matrix.mulVecLin_apply] at this
end Formalism.L2.SG.RealObj.EnergyConvJ
