-- Prove2me | Definitions.hex_2f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockLiftActionOnPrincipalCongruenceFixedVectors
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockLiftActionOnPrincipalCongruenceFixedVectors
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:26:32.341798+00:00
-- url     : https://prove2.me/theorems/2f7af142-7f5f-5e90-854c-9eac2fb04fd1
-- title:
--   Block Lift Action On Principal Congruence Fixed Vectors
-- statement:
--   Definitions and structural lemmas for Block Lift Action On Principal Congruence Fixed Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BlockLiftActionOnPrincipalCongruenceFixedVectors.lean

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
namespace GlobalTheory.SerSys.BlockLift
open ValuativeRel Formalism.MainNotions.ArithmeticCylinders
section Val
variable {g : ℕ} [Fact g.Prime] {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
end Val
end GlobalTheory.SerSys.BlockLift
namespace GlobalTheory.SerSys.BlockLift
open ValuativeRel Formalism.MainNotions.ArithmeticCylinders
section Mat
variable {g : ℕ} [Fact g.Prime]
def bm (r t : ℕ) (h : Gn g r) : Mt g (r + t) := fun i j =>
  if (i : ℕ) < r ∧ (j : ℕ) < r then entN (h : Mt g r) i j
  else if r ≤ (i : ℕ) ∧ r ≤ (j : ℕ) then entN ((1 : Gn g t) : Mt g t) (i - r) (j - r) else 0
end Mat
end GlobalTheory.SerSys.BlockLift
namespace GlobalTheory.SerSys.BlockLift
open ValuativeRel Formalism.MainNotions.ArithmeticCylinders
end GlobalTheory.SerSys.BlockLift


