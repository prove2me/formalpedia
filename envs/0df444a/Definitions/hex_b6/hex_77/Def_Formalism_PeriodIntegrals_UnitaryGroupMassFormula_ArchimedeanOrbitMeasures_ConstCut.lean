-- Prove2me | Definitions.hex_b6.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstCut
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstCut
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T19:12:30.372707+00:00
-- url     : https://prove2.me/theorems/b677ec7c-16e9-5fba-a837-e211345e7e2e
-- title:
--   Const Cut
-- statement:
--   Definitions and structural lemmas for Const Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ConstCut.lean

import Mathlib
import Definitions.hex_7e.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
abbrev HmI {D : D7} (X : HidaSetting D) : Type :=
  HermR (Ainf X.B.I.F) X.B.I.cm.sig (D.R.rS + 1 + D.R.rS)
abbrev MfI {D : D7} (X : HidaSetting D) : Type :=
  Matrix (Fin (D.R.rS + 1 + D.R.rS)) (Fin (D.R.rS + 1 + D.R.rS)) (Ainf X.B.I.F ⊗[X.B.I.F] X.B.I.E)
def Y0 {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) : TupI X :=
  ratTup (Ainf X.B.I.F) (tupH (frameOf X u'))
def rmulT {D : D7} (X : HidaSetting D) (a : MfI X) (Y : TupI X) : TupI X :=
  fun b i => ∑ c, a c b * Y c i
def GramMeas : Prop := ∀ {D : D7} (X : HidaSetting D) (S : Set (HmI X)), MeasurableSet S →
    MeasurableSet (gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J ⁻¹' (Subtype.val '' S))
def OrbMeas : Prop := ∀ {D : D7} (X : HidaSetting D) (u' : D.what₂.Word), Measurable (orbM X u')
def KPos : Prop := ∀ {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ) hT μinf νinf fibInf,
    PushHyp X u' ψ hT μinf νinf fibInf → 0 < KVal X u'
def PolarLoc : Prop := ∀ {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ) hT μinf νinf fibInf,
    PushHyp X u' ψ hT μinf νinf fibInf →
    ∃ (Ω : Set (HmI X)) (a : HmI X → MfI X) (KT : HmI X → ℝ),
      Ω ∈ 𝓝 (TI X u' hT) ∧ a (TI X u' hT) = 1 ∧ ContinuousAt a (TI X u' hT) ∧
      KT (TI X u' hT) = KVal X u' ∧ ContinuousAt KT (TI X u' hT) ∧
      ∀ φ : TupI X → ENNReal, Measurable φ → ∀ S ⊆ Ω, MeasurableSet S →
        ∫⁻ y in gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J ⁻¹' (Subtype.val '' S) ∩ IndI X, φ y ∂μinf =
          ∫⁻ T in S, (ENNReal.ofReal (KT T))⁻¹ *
            ∫⁻ g, φ (g • rmulT X (a T) (Y0 X u')) ∂X.measG.μGinf ∂νinf
def PushCont : Prop := ∀ {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ) hT μinf νinf fibInf,
    PushHyp X u' ψ hT μinf νinf fibInf →
    ∀ a : HmI X → MfI X, a (TI X u' hT) = 1 → ContinuousAt a (TI X u' hT) →
    ∃ φ : TupI X → ℝ, Continuous φ ∧ Measurable φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ IndI X ∧ (∀ y, 0 ≤ φ y) ∧
      0 < ∫⁻ g, ENNReal.ofReal (φ (g • Y0 X u')) ∂X.measG.μGinf ∧
      ∫⁻ g, ENNReal.ofReal (φ (g • Y0 X u')) ∂X.measG.μGinf < ⊤ ∧
      ContinuousAt (fun T => ∫⁻ g, ENNReal.ofReal (φ (g • rmulT X (a T) (Y0 X u'))) ∂X.measG.μGinf)
        (TI X u' hT)
def HermLF : Prop := ∀ {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ) hT μinf νinf fibInf,
    PushHyp X u' ψ hT μinf νinf fibInf → ∃ V ∈ 𝓝 (TI X u' hT), νinf V < ⊤
end PI.AprimeInfW


