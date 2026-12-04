-- Prove2me | Definitions.hex_d3.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGOne
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:01:04.789149+00:00
-- url     : https://prove2.me/theorems/d3a0b8eb-aa44-5a48-a9b1-f8f233e98cf8
-- title:
--   Conv GOne
-- statement:
--   Definitions and structural lemmas for Conv GOne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/ConvGOne.lean

import Mathlib
import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ConvGGlob
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_aa.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_SettingExistsOfGap
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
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
open scoped InnerProductSpace ENNReal
namespace Formalism.L2.S.Pv.ConvG
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.EnergyAbs Formalism.L2.S.Pv.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def Kv {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (w : D.what₂.Word) (v : InfinitePlace X.B.I.F)
    (a : Formalism.REAL.UJ (X.B.I.ε v)) : ℝ≥0∞ :=
  ‖X.Wloc w v a‖ₑ * ∫⁻ b, ‖⟪X.B.σ v (uMat a) (X.B.w v), X.B.σ v (uMat b) (X.B.w v)⟫_ℂ‖ₑ * ‖X.Wloc w v b‖ₑ
    ∂(Formalism.REAL.muG (X.B.I.ε v))
def LocQuad1 : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (w : D.what₂.Word) (μS νl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v)))
    (C : ℝ≥0∞), Formalism.L2.SG.Pf.WuDec.QuotWit X w μS νl C → ∀ v, ∫⁻ a, Kv X w v a ∂(νl v) < ⊤
section Pf
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
@[irreducible] def hv (v : InfinitePlace X.B.I.F) (a b : Formalism.REAL.UJ (X.B.I.ε v)) (w : D.what₂.Word) : ℝ≥0∞ :=
  ‖⟪X.B.σ v (uMat a) (X.B.w v), X.B.σ v (uMat b) (X.B.w v)⟫_ℂ‖ₑ * ‖X.Wloc w v b‖ₑ
end Pf
end Formalism.L2.S.Pv.ConvG


