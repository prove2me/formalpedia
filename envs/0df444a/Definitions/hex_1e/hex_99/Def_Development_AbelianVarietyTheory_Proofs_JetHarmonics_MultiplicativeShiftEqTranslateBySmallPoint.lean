-- Prove2me | Definitions.hex_1e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:47:39.635803+00:00
-- url     : https://prove2.me/theorems/1e996c6c-1e38-4cf6-8a29-cab6094ca99d
-- title:
--   Multiplicative Shift Eq Translate By Small Point
-- statement:
--   Definitions and structural lemmas for Multiplicative Shift Eq Translate By Small Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MultiplicativeShiftEqTranslateBySmallPoint.lean

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DvdAevalSubAevalTwo
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
namespace GlobalTheory.MomOne.SmallTranslate
variable {q : ℕ} [Fact q.Prime]
def Peq (W : WeierstrassCurve ℂ_[q]) : MvPolynomial (Fin 2) ℂ_[q] :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.C W.a₁ * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C W.a₂ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.C W.a₃ * MvPolynomial.X 1 ^ 2 + MvPolynomial.C W.a₄ * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.C W.a₆ * MvPolynomial.X 1 ^ 3
def Pu (W : WeierstrassCurve ℂ_[q]) (c : ℂ_[q]) : MvPolynomial (Fin 2) ℂ_[q] :=
  MvPolynomial.C c * (1 - MvPolynomial.C W.a₁ * MvPolynomial.X 0 - MvPolynomial.C W.a₂ * MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.C W.a₃ * MvPolynomial.X 1 - 2 * MvPolynomial.C W.a₄ * MvPolynomial.X 0 * MvPolynomial.X 1 - 3 * MvPolynomial.C W.a₆ * MvPolynomial.X 1 ^ 2)
def Pw (W : WeierstrassCurve ℂ_[q]) (c : ℂ_[q]) : MvPolynomial (Fin 2) ℂ_[q] :=
  MvPolynomial.C c * (3 * MvPolynomial.X 0 ^ 2 + MvPolynomial.C W.a₁ * MvPolynomial.X 1 + 2 * MvPolynomial.C W.a₂ * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C W.a₄ * MvPolynomial.X 1 ^ 2)
def IntLt (n : ℕ) (f : ℂ_[q]⟦X⟧) : Prop := ∀ m < n, ‖coeff m f‖ ≤ 1
end GlobalTheory.MomOne.SmallTranslate


