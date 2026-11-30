-- Prove2me | Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:43:44.209996+00:00
-- url     : https://prove2.me/theorems/1c575b38-6f00-4855-892f-f839e99e35f6
-- title:
--   XLe Of Sq Le FMul R
-- statement:
--   Definitions and structural lemmas for XLe Of Sq Le FMul R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}
def RowsFirst (L : SizeData₂ D) (C : ℝ) : Prop :=
  (D.R.f : ℝ) * D.R.r ≤ L.sc.x ^ C ∧ |L.logDerivativeAtOne| ≤ L.sc.x ^ L.sc.eps
def RowsSecond (L : SizeData₂ D) : Prop :=
  L.sc.x ^ 2 ≤ (D.R.f : ℝ) * (D.R.r : ℝ) ∧
  logdE D / (2 * (D.R.f : ℝ)) + |L.logDerivativeAtOne| ≤ 2 * L.sc.L ∧
  (2 * (D.R.f : ℝ) * (D.R.m : ℝ)) ^ 4 ≤ D.host.rdE ^ 3
end GlobalTheory.ConstCompare
end


