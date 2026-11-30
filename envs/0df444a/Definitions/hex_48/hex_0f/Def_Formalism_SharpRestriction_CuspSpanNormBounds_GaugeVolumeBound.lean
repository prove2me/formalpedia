-- Prove2me | Definitions.hex_48.hex_0f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GaugeVolumeBound
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_GaugeVolumeBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:07:13.511462+00:00
-- url     : https://prove2.me/theorems/480ff91c-1c40-5250-978b-53fe3c669442
-- title:
--   Gauge Volume Bound
-- statement:
--   Definitions and structural lemmas for Gauge Volume Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GaugeVolumeBound.lean

import Definitions.hex_f1.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeVolRatio
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FundamentalDomainUnfolding
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.MainNotions.BridgeVolRatio
open scoped ENNReal
def GamY (I : AutInst) (y : I.Gf) : Set I.GA := {γ | γ ∈ I.GFset ∧ y⁻¹ * γ.2 * y ∈ I.Kset}
def IsFundInf (I : AutInst) (y : I.Gf) (μ : Measure I.Ginf) (D : Set I.Ginf) : Prop :=
  MeasurableSet D ∧ (∀ z : I.Ginf, ∃ γ ∈ GamY I y, γ.1 * z ∈ D) ∧
    ∀ γ ∈ GamY I y, γ ≠ 1 → μ ((fun z => γ.1 * z) '' D ∩ D) = 0
def muInf (I : AutInst) : Measure I.Ginf := Measure.pi fun v => Formalism.REAL.muG (I.ε v)
def ClassReps (I : AutInst) (ys : Finset I.Gf) : Prop :=
  (∀ x : I.Gf, ∃ γ ∈ I.GFset, ∃ y ∈ ys, ∃ k ∈ I.Kset, x = γ.2 * y * k) ∧
    ∀ y ∈ ys, ∀ y' ∈ ys, (∃ γ ∈ I.GFset, ∃ k ∈ I.Kset, y' = γ.2 * y * k) → y = y'
def UnfoldVol : Prop :=
  ∀ (I : AutInst) (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf] (fund : Set I.GA),
    I.IsFundDom (I.muA μf) fund →
    ∃ ys : Finset I.Gf, ClassReps I ys ∧
      (∃ D : I.Gf → Set I.Ginf, ∀ y ∈ ys, IsFundInf I y (muInf I) (D y)) ∧
      ∀ D : I.Gf → Set I.Ginf, (∀ y ∈ ys, IsFundInf I y (muInf I) (D y)) →
        I.muA μf fund = μf I.Kset * ∑ y ∈ ys, muInf I (D y)
def FundInfExists : Prop := ∀ (I : AutInst) (y : I.Gf), ∃ D : Set I.Ginf, IsFundInf I y (muInf I) D
def CovolSum (X : CData) (R : ℝ) : Prop :=
  ∀ (ys : Finset X.I.Gf) (D : X.I.Gf → Set X.I.Ginf), ClassReps X.I ys →
    (∀ y ∈ ys, IsFundInf X.I y (muInf X.I) (D y)) →
    ∑ y ∈ ys, muInf X.I (D y) ≤ ENNReal.ofReal (X.I.gaugeU * R)
end Formalism.MainNotions.FundamentalDomainUnfolding
end


