-- Prove2me | Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzKFour
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:41:58.709432+00:00
-- url     : https://prove2.me/theorems/98f3de70-0351-4013-bf1f-3b161c755d1d
-- title:
--   Dz KFour
-- statement:
--   Definitions and structural lemmas for Dz KFour, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKFour.lean

import Mathlib
import Definitions.hex_42.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsUnitIffCharpolyCoeffZeroNe
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_EqZeroOfNotPrimaryStatement
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvertibleEndInnerProductRootPowerSumMobiusStatement
import Definitions.hex_b1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobiStatement
import Definitions.hex_c0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyLinearEquiStatement
import Definitions.hex_07.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL
noncomputable section
namespace DiscreteGroups.sglob.DzType.Kon
variable {F : Type} [Field F] [Finite F]
def tor (F : Type) [Field F] [Finite F] (n : ℕ) : Set (AlgebraicClosure F) :=
  {α | α ^ (Nat.card F ^ n - 1) = 1}
def hT (n : ℕ) (ψ : F → ℂ) (β : AlgebraicClosure F) : ℂ :=
  ψ (-((minpoly F β) ^ (n / (minpoly F β).natDegree)).nextCoeff)
def aC (n : ℕ) (θ : AlgebraicClosure F →* ℂ) (h : AlgebraicClosure F → ℂ) (l : ℕ) : ℂ :=
  ((Nat.card F ^ n - 1 : ℕ) : ℂ)⁻¹ * ∑ᶠ β ∈ tor F n, h β * star (θ β ^ l)
end DiscreteGroups.sglob.DzType.Kon


