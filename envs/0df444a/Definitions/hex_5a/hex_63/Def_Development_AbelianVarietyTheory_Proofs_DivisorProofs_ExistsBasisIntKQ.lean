-- Prove2me | Definitions.hex_5a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisIntKQ
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisIntKQ
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:42:54.930105+00:00
-- url     : https://prove2.me/theorems/5a63a755-bcc3-5bd7-b94e-75fe074e9ecb
-- title:
--   Exists Basis Int KQ
-- statement:
--   Definitions and structural lemmas for Exists Basis Int KQ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisIntKQ.lean

import Mathlib
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchMu
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.BCFL
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.IntBasisKQ
open ReciprocityTheory.DiscreteGroups.LocalClassField
variable (p : ℕ) [Fact p.Prime]
end GlobalTheory.IntBasisKQ
namespace GlobalTheory.IntBasisKQ
variable (p : ℕ) [Fact p.Prime]
section Tensor
variable {A B : Type} [CommRing A] [Algebra ℚ_[p] A] [CommRing B] [Algebra ℚ_[p] B]
  {ι κ : Type} [Fintype ι] [Fintype κ] (β : Module.Basis ι ℚ_[p] A) (γ : Module.Basis κ ℚ_[p] B)
  (OA : Subring A) (OB : Subring B)
def IntCoord (z : A ⊗[ℚ_[p]] B) : Prop := ∀ k, ‖(β.tensorProduct γ).repr z k‖ ≤ 1
variable {p β γ}
variable {OA OB}
end Tensor
end GlobalTheory.IntBasisKQ
namespace GlobalTheory.IntBasisKQ
end GlobalTheory.IntBasisKQ


