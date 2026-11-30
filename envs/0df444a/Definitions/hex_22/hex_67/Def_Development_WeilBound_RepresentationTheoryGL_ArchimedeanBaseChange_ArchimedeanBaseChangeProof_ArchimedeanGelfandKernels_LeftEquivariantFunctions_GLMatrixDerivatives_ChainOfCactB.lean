-- Prove2me | Definitions.hex_22.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfCactB
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfCactB
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T00:38:40.495281+00:00
-- url     : https://prove2.me/theorems/226793c5-29bc-52a5-83b9-c81b5b77135d
-- title:
--   Chain Of Cact B
-- statement:
--   Definitions and structural lemmas for Chain Of Cact B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GLMatrixDerivatives/ChainOfCactB.lean

import Definitions.hex_de.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfSt
import Definitions.hex_2d.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_ChainOfCactA
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Theorems.hex_de.hex_7c.Thm_GlobalTheory_CompanionTheory_LengthGL_contDiffOn_inv
import Theorems.hex_45.hex_e9.Thm_GlobalTheory_CompanionTheory_LengthGL_contDiffOn_lg
import Theorems.hex_86.hex_57.Thm_GlobalTheory_CompanionTheory_LengthGL_differentiableAt_inv
import Theorems.hex_6f.hex_7a.Thm_GlobalTheory_CompanionTheory_LengthGL_fderiv_inv_mul
import Theorems.hex_b0.hex_4a.Thm_GlobalTheory_CompanionTheory_LengthGL_isCompact_G
import Theorems.hex_3e.hex_26.Thm_GlobalTheory_CompanionTheory_LengthGL_isOpen_GLs
import Theorems.hex_77.hex_09.Thm_GlobalTheory_CompanionTheory_LengthGL_lg_mul_le
import Theorems.hex_d5.hex_1d.Thm_GlobalTheory_CompanionTheory_LengthGL_mem_GLs_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology Metric Set
open scoped ContDiff
namespace PositivityTheory.RgBcC.LfSt.ChainPf.Cact
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open GlobalTheory.CompanionTheory.LengthGL (isOpen_GLs contDiffOn_inv mem_GLs_val isCompact_G lg_mul_le fderiv_inv_mul
  differentiableAt_inv contDiffOn_lg)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def mulR (z : Mat n) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w * z, map_add' := fun a b => Matrix.add_mul a b z,
      map_smul' := fun c a => Matrix.smul_mul c a z }
def mulL (x : Mat n) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => x * w, map_add' := fun a b => Matrix.mul_add x a b,
      map_smul' := fun c a => Matrix.mul_smul x c a }
def Psi {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (k : Mat n → (V →L[ℂ] V)) (f : Mat n → V)
    (p : Mat n × Mat n) : V :=
  k (p.1⁻¹ * p.2) (f p.2)
section Int
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
end Int
end PositivityTheory.RgBcC.LfSt.ChainPf.Cact


