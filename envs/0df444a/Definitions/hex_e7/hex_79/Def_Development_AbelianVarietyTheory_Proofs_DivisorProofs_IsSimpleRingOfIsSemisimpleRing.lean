-- Prove2me | Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T23:02:31.264138+00:00
-- url     : https://prove2.me/theorems/e7799c22-972c-570d-a09f-48accb712d73
-- title:
--   Is Simple Ring Of Is Semisimple Ring
-- statement:
--   Definitions and structural lemmas for Is Simple Ring Of Is Semisimple Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSimpleRingOfIsSemisimpleRing.lean

import Mathlib
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
namespace GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
end GlobalTheory.UPel.HT
open NumberField
namespace GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.UPel.HT
noncomputable section
open scoped TensorProduct
namespace GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
def Datum.toReal (D : Datum p) : D.VQ →ₗ[ℤ] ℝ ⊗[ℤ] D.La :=
  ((Algebra.linearMap ℚ ℝ).restrictScalars ℤ).rTensor D.La
def Datum.actReal (D : Datum p) (x : D.O) : ℝ ⊗[ℤ] D.La →ₗ[ℝ] ℝ ⊗[ℤ] D.La :=
  LinearMap.baseChange ℝ (DistribMulAction.toLinearMap ℤ D.La x)
end GlobalTheory.UPel.HT
end
namespace GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.UPel.HT


