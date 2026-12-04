-- Prove2me | Definitions.hex_fb.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBesselLoc
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBesselLoc
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:30:08.822283+00:00
-- url     : https://prove2.me/theorems/fbc6f41b-5549-5fd8-9ae6-d23115da08ce
-- title:
--   Wu Bessel Loc
-- statement:
--   Definitions and structural lemmas for Wu Bessel Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuBesselLoc.lean

import Mathlib
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped ENNReal
open Matrix
namespace Formalism.L2.SG.Pf.WuBL
def ReproTr : Prop :=
  ∀ (k r : ℕ) (μG : Measure (Formalism.QuantumDeterminants.Mt k r)), Formalism.FourierDecayAlt.B.IsHaarOn (Formalism.FourierDecayAlt.B.GV k r) μG →
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Formalism.FourierDecayAlt.B.Mat k r → (H →L[ℂ] H)),
    Formalism.QuantumDeterminants.IsCRepOn (Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) σ →
    (∀ g ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), ∀ x, ‖σ g x‖ = ‖x‖) →
  ∀ (Vp : Type) [NormedAddCommGroup Vp] [NormedSpace ℂ Vp] (W : Formalism.FourierDecayAlt.B.Mat k r → Vp) (w : H)
    (y : Formalism.FourierDecayAlt.B.Mat k r), y ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r) →
    (∀ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r),
      Integrable (fun g : Formalism.QuantumDeterminants.Mt k r => eFun μG σ w (Matrix.of g) • W (x * Matrix.of g)) μG ∧
      rconv μG (eFun μG σ w) W x = W x) →
    ∀ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r),
      Integrable (fun g : Formalism.QuantumDeterminants.Mt k r => eFun μG σ (σ y w) (Matrix.of g) • (fun x => W (x * y)) (x * Matrix.of g)) μG ∧
      rconv μG (eFun μG σ (σ y w)) (fun x => W (x * y)) x = W (x * y)
def L2RightTranslation : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ), Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z →
  ∀ (μG μS ν : Measure (Formalism.QuantumDeterminants.Mt k r)), Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) μG →
    Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.Sset k r z) μS → Formalism.MainNotions.S.IsQuotMeas μG μS ν →
  ∀ (Vp : Type) [NormedAddCommGroup Vp] (W : Formalism.FourierDecayAlt.B.Mat k r → Vp),
    ContinuousOn W (Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) → (∀ x, x ∉ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r) → W x = 0) →
    (∀ s ∈ Formalism.QuantumDeterminants.Sset k r z, ∀ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), ‖W (s * x)‖ = ‖W x‖) →
  ∀ y ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), l2SG ν (fun x => W (x * y)) = l2SG ν W
def GapOfHyp : Prop :=
  ∀ (D : D7), Formalism.L2.SG.ConcreteSettingExists.GapHyp D → ∀ τ : D.what₂.Tau,
    ∃ h : ℝ, Formalism.QuantumDeterminants.GapAtLeast (epsSH D.R) (lamD D τ) h ∧ Formalism.FourierDecayAlt.ThreeDimData.GapOK D.R.k D.R.rS h
section Facts
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
end Facts
section Side
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
def cS (D : D7) : ℂ := ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ)
end Side
end Formalism.L2.SG.Pf.WuBL


