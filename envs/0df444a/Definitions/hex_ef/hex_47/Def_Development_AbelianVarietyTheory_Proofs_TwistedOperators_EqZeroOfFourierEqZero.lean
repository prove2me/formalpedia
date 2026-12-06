-- Prove2me | Definitions.hex_ef.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFourierEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFourierEqZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T19:56:29.647481+00:00
-- url     : https://prove2.me/theorems/ef479081-4bbd-51ef-92a4-06b4551d3115
-- title:
--   Eq Zero Of Fourier Eq Zero
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Fourier Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFourierEqZero.lean

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory BoundedContinuousFunction
open scoped NNReal ENNReal
noncomputable section
namespace GlobalTheory.CharFourierInj
variable {G A : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup A]
def bchar (χ : A → G → ℂ) (hc : ∀ a, Continuous (χ a)) (hn : ∀ a x, ‖χ a x‖ = 1) (a : A) : G →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨χ a, hc a⟩ 2 fun x y => by
    calc dist (χ a x) (χ a y) ≤ ‖χ a x‖ + ‖χ a y‖ := dist_le_norm_add_norm _ _
      _ = 2 := by rw [hn, hn]; norm_num
end GlobalTheory.CharFourierInj
namespace GlobalTheory.CharFourierInj
variable {G A : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup A]
end GlobalTheory.CharFourierInj
end
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.AdelicMatFourier
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
end GlobalTheory.AdelicMatFourier
namespace GlobalTheory.AdelicMatFourier
end GlobalTheory.AdelicMatFourier
end


