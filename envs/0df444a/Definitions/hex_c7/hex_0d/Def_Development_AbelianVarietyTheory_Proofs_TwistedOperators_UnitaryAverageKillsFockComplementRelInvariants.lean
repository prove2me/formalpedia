-- Prove2me | Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAverageKillsFockComplementRelInvariants
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAverageKillsFockComplementRelInvariants
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:02:01.517154+00:00
-- url     : https://prove2.me/theorems/c70d8c12-976f-595d-abf2-029494284f41
-- title:
--   Unitary Average Kills Fock Complement Rel Invariants
-- statement:
--   Definitions and structural lemmas for Unitary Average Kills Fock Complement Rel Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryAverageKillsFockComplementRelInvariants.lean

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_67.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSFockColumnSubstitutionUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory
noncomputable section
namespace GlobalTheory.UnitaryAvg
open MvPolynomial GlobalTheory.MinorFrame
open scoped Pointwise
variable {ι : Type} [Fintype ι]
section Meas
variable {K : Type} [Group K] [MeasurableSpace K] {a d : ℕ}
end Meas
end GlobalTheory.UnitaryAvg
namespace GlobalTheory.UnitaryAvg
open MvPolynomial GlobalTheory.MinorFrame
variable {ι : Type} [Fintype ι] {K : Type} [Group K] [MeasurableSpace K] {a d : ℕ}
def Mg (ρ : K →* (ι → Matrix.unitaryGroup (Fin a) ℂ)) (g : K) : ι → Matrix (Fin a) (Fin a) ℂ :=
  fun τ => (ρ g τ : Matrix (Fin a) (Fin a) ℂ)
def cc (n : ι → ℕ) (ρ : K →* (ι → Matrix.unitaryGroup (Fin a) ℂ)) (g : K) : ℂ :=
  ∏ τ, (ρ g τ : Matrix (Fin a) (Fin a) ℂ).det ^ (-(n τ : ℤ))
end GlobalTheory.UnitaryAvg


