-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc.bd4_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:19:36.194999+00:00
-- url     : https://prove2.me/submissions/c8d80297-e933-4480-b277-889f8a64f1bd

import Definitions.hex_89.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_FrobStep
import Definitions.hex_ad.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_NormAddLeKur
import Definitions.hex_e4.hex_a6.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_TransposeMulBlockDiagMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Matrix
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc
open Formalism.L2.Th1.Top.FrP
variable {K : Type*} [CommRing K] {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc
theorem _root_.solution (P : Matrix n n K) : (bd4 P)ᵀ = bd4 Pᵀ := by
  ext x y
  simp only [bd4, transpose_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.Loc
