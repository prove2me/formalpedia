-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.ChartEx.dualAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:19:33.76103+00:00
-- url     : https://prove2.me/submissions/40962bb4-712e-49e3-8c33-7d76d8c322e1

import Mathlib
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_4c.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalMulStatement
import Definitions.hex_25.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateLatticeBaseChangePairingStatement
import Definitions.hex_63.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsHodgeTateFunctionalStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_b9.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalEndomorphismStatement
import Definitions.hex_c5.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalUniqueStatement
import Definitions.hex_6f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HTChartExistsHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.ChartEx
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
variable {R : Type} [CommRing R] {E : Type} [Field E] [NumberField E] {N : ℕ} {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.ChartEx
theorem _root_.solution {L : Type} [AddCommGroup L] [Module R L] (ρ : 𝓞 E →+* Module.End R L) (σ : 𝓞 E ≃+* 𝓞 E)
    (a : 𝓞 E) (w : Module.Dual R L) : dualAct ρ σ a w = w ∘ₗ ρ (σ a) := rfl
end GlobalTheory.CompanionTheory.Ar.BT.ChartEx
