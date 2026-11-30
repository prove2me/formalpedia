-- Prove2me | Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:53:42.632859+00:00
-- url     : https://prove2.me/theorems/3cce0453-006a-51b4-8668-1840d9685d98
-- title:
--   Period Map Rigidity
-- statement:
--   Definitions and structural lemmas for Period Map Rigidity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapRigidity.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveClosedOneFormStatement
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicIsRealPartHolomorphicStatement
import Definitions.hex_a5.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplyConnectedCoverStatement
import Definitions.hex_90.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricTranslationInvariantStatement
import Definitions.hex_43.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatAltBis
import Definitions.hex_fd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcSubOfContDiffOnStatement
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCharacterEqExpRiemannFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
namespace GlobalTheory.FlatRigidity
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def thF (τ : E → Matrix (Fin g) (Fin g) ℂ) (x : Fl g) (P : Pt E g) : ℂ :=
  Complex.exp (2 * π * Complex.I * thetaExp (τ P.1) x P.2)
def thM (τ : E → Matrix (Fin g) (Fin g) ℂ) (P : Pt E g) : ℝ :=
  Real.exp (-2 * π * ((fun i => (P.2 i).im) ⬝ᵥ ((((τ P.1).map Complex.im)⁻¹) *ᵥ fun i => (P.2 i).im)))
end GlobalTheory.FlatRigidity
end
noncomputable section
namespace GlobalTheory.FlatRigidity
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end GlobalTheory.FlatRigidity
end
noncomputable section
namespace GlobalTheory.FlatRigidity
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end GlobalTheory.FlatRigidity
end
noncomputable section
namespace GlobalTheory.FlatRigidity
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end GlobalTheory.FlatRigidity
end


