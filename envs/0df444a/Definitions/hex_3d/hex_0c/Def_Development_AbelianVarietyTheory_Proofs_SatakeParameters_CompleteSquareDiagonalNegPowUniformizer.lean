-- Prove2me | Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompleteSquareDiagonalNegPowUniformizer
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompleteSquareDiagonalNegPowUniformizer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:50:02.956567+00:00
-- url     : https://prove2.me/theorems/3d0c0cf9-fc8e-5938-bf76-f4ebbfa253cc
-- title:
--   Complete Square Diagonal Neg Pow Uniformizer
-- statement:
--   Definitions and structural lemmas for Complete Square Diagonal Neg Pow Uniformizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompleteSquareDiagonalNegPowUniformizer.lean

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_b4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalThetaPairExistence
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.Hk3.SquareDiag
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n' : ℕ}
def selE (a : Fin n' → ℕ) (n : ℕ) : Matrix (Fin n') (Fin n) L :=
  Matrix.of fun i p => if (i : ℕ) = (p : ℕ) ∧ 0 < a i then 1 else 0
def halfSel (a : Fin n' → ℕ) (i j : Fin n') : L :=
  if a i < a j ∨ (a i = a j ∧ (i : ℕ) < (j : ℕ)) then 1 else if (i : ℕ) = (j : ℕ) then 2⁻¹ else 0
end GlobalTheory.Hk3.SquareDiag
namespace GlobalTheory.Hk3.SquareDiag
end GlobalTheory.Hk3.SquareDiag


