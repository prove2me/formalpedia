-- Prove2me | Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T19:12:05.862639+00:00
-- url     : https://prove2.me/theorems/c4fcd0a2-1dc9-5287-af62-f7e0de4e1d38
-- title:
--   Carrier Joint Quot Geo
-- statement:
--   Definitions and structural lemmas for Carrier Joint Quot Geo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotGeo.lean

import Mathlib
import Definitions.hex_7a.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotMeas
import Definitions.hex_04.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_QuotIndepPf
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
open scoped ENNReal
open Matrix
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Chart
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {C : Type*} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
end Chart
variable {D : D7}
def StVGeo (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) : Prop :=
  ∀ w, OkPt X u u' w → ∀ v : InfinitePlace X.B.I.F,
    ((1 : Formalism.REAL.UJ (X.B.I.ε v)) ∈ StV X u u' (gamW X u u' w) v ∧
      (∀ s ∈ StV X u u' (gamW X u u' w) v, ∀ t ∈ StV X u u' (gamW X u u' w) v,
        s * t ∈ StV X u u' (gamW X u u' w) v) ∧
      ∀ s ∈ StV X u u' (gamW X u u' w) v, s⁻¹ ∈ StV X u u' (gamW X u u' w) v) ∧
    ∃ φ : (FreeE w → ℂ) → Formalism.REAL.UJ (X.B.I.ε v), Continuous φ ∧
      (∀ c, φ c ∈ StV X u u' (gamW X u u' w) v) ∧
      (∀ y ∈ StV X u u' (gamW X u u' w) v, φ (stCoordV X u' w (gamW X u u' w) v y) = y) ∧
      (∀ c, stCoordV X u' w (gamW X u u' w) v (φ c) = c) ∧
      (∀ s ∈ StV X u u' (gamW X u u' w) v,
        MeasurePreserving (fun c => stCoordV X u' w (gamW X u u' w) v (s * φ c))) ∧
      MeasurePreserving (fun c => stCoordV X u' w (gamW X u u' w) v (φ c)⁻¹)
end Formalism.L2.SG.Pf.Carrier.JointQuot


