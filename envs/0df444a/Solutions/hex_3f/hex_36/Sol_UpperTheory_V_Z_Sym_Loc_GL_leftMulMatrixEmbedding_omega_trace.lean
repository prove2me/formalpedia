-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.GL.leftMulMatrixEmbedding_omega_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:22:32.440109+00:00
-- url     : https://prove2.me/submissions/1662474e-dd78-4e5f-a30b-945fc7ce8596

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_21.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeProperties_LeftMulMatrixEmbeddingDetEqNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc Matrix
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.GL
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc.GL
theorem _root_.solution : (j0 τ ω).trace = τ := by
  simp [Matrix.trace_fin_two, Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis]
end UpperTheory.V.Z.Sym.Loc.GL
