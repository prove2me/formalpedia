-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.j_det_omega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:25:45.029914+00:00
-- url     : https://prove2.me/submissions/3a4ef46f-d9a2-431f-830f-cb069ab71d01

import Definitions.hex_0f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzkLaw
import Definitions.hex_17.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsOfGOrbNe
import Theorems.hex_f1.hex_60.Thm_UpperTheory_V_Z_Sym_Loc_j_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution (j : Etau K τ →ₐ[K] Matrix (Fin 2) (Fin 2) K) (hj : (j ω).trace = τ) : (j ω).det = 1 := by
  have h := congrFun (congrFun (j_sq j) 0) 0
  rw [Matrix.trace_fin_two] at hj
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h
  rw [Matrix.det_fin_two]
  linear_combination (j ω 0 0) * hj - h
end UpperTheory.V.Z.Sym.Loc
