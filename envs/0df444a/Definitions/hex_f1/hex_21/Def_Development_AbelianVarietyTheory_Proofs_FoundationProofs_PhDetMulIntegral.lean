-- Prove2me | Definitions.hex_f1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PhDetMulIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PhDetMulIntegral
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:41:52.169746+00:00
-- url     : https://prove2.me/theorems/f12146ab-fa0b-56da-a796-727df6e6ee03
-- title:
--   Ph Det Mul Integral
-- statement:
--   Definitions and structural lemmas for Ph Det Mul Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PhDetMulIntegral.lean

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_16.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaussianUnitaryStatement
import Definitions.hex_ff.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeisenbergReproducingKernelSumSpecStatement
import Definitions.hex_7e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryFiniteGaussSumPhaseRootOfUnityStatement
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralUnfoldFundamentalDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.UnitaryTheta
open scoped BigOperators ComplexConjugate Real Classical
noncomputable section
namespace GlobalTheory.UnitaryTheta.Graph
section Alg
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def term (H : Sesq V) (a : V ≃ₗ[ℂ] V) (α : V → ℂ) (x z : V) : ℂ :=
  α x * kerTerm H x (a z) z * cexp (-(π : ℂ) * H z z)
end Alg
end GlobalTheory.UnitaryTheta.Graph


