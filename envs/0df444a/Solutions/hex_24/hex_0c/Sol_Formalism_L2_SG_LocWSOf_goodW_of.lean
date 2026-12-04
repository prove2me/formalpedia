-- Prove2me | solution 1 for Formalism.L2.SG.LocWSOf.goodW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:28:30.411148+00:00
-- url     : https://prove2.me/submissions/867c6d0e-0214-4cdb-9846-b13e54138c84

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped InnerProductSpace Classical ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocWSOf
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.LocWSOf
theorem _root_.solution (C : Choice X θ) (u u' : D.what₂.Word) (τ : D.what₂.Tau)
    (hc : ColsTypeTr C u τ) (hc' : ColsTypeTr C u' τ) (hz : ZTr C u τ) (hz' : ZTr C u' τ) (hh : HaarTr C τ) :
    GoodW D τ u u' θ (locW C u u' τ) := by
  have hz1 : Formalism.QuantumDeterminants.inWb D.R.k D.R.rS (zB X (C.Qi τ) u τ) ∧ Formalism.QuantumDeterminants.Tz D.R.k D.R.rS (zB X (C.Qi τ) u τ) = Tr D u := hz
  have hz2 : Formalism.QuantumDeterminants.inWb D.R.k D.R.rS (zB X (C.Qi τ) u' τ) ∧ Formalism.QuantumDeterminants.Tz D.R.k D.R.rS (zB X (C.Qi τ) u' τ) = Tr D u' := hz'
  unfold GoodW
  exact ⟨hc, hc', hz1.1, hz2.1, hz1.2, hz2.2, hh, C.muW_haar u τ, C.muW_one u τ, C.muW_haar u' τ, C.muW_one u' τ, rfl,
    C.nuS_q u τ, C.nuS_q u' τ⟩
end Formalism.L2.SG.LocWSOf
