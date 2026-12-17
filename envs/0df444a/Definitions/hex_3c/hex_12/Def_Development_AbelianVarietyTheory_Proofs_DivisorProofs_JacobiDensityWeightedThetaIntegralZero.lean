-- Prove2me | Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:19:00.723679+00:00
-- url     : https://prove2.me/theorems/3c12ff4a-c3b1-5882-9efb-a31fc2670354
-- title:
--   Jacobi Density Weighted Theta Integral Zero
-- statement:
--   Definitions and structural lemmas for Jacobi Density Weighted Theta Integral Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobiDensityWeightedThetaIntegralZero.lean

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_6e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralLeadingMinorFlagDensityPosDef
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_StarInvMulVecDotProductMulVecInvMulVec
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.MixDens
open GlobalTheory.FlagFibre (Low uni dens)
open scoped ComplexOrder MatrixOrder
namespace GlobalTheory.MixDens.Canon
variable {m : ℕ}
def blk (G : Matrix (Fin m) (Fin m) ℂ) (n : Low m → ℂ) (j : Fin (m + 1)) : Matrix (Fin j) (Fin j) ℂ :=
  (chg (uni n) G).submatrix (Fin.castLE (Nat.le_of_lt_succ j.isLt)) (Fin.castLE (Nat.le_of_lt_succ j.isLt))
def logMinor (G : Matrix (Fin m) (Fin m) ℂ) (n : Low m → ℂ) (j : Fin (m + 1)) : ℝ := Real.log (blk G n j).det.re
end GlobalTheory.MixDens.Canon


