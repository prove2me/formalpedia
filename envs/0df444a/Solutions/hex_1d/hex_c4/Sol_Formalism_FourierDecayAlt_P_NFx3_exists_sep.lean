-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.exists_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:45:04.228231+00:00
-- url     : https://prove2.me/submissions/c6c27538-92ff-4cae-ab34-d4412e66644a

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_e3.hex_d0.Thm_Formalism_FourierDecayAlt_P_NFx3_eval_xPoly
import Theorems.hex_98.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx3_xPoly_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (P : M.Par) (hP : P.OK) (hTy : M.TyComplete) :
    ∃ Y0 : ℂ, ∀ ρ σ : M.Ty P, ρ ≠ σ → M.xC P ρ Y0 ≠ M.xC P σ Y0 := by
  classical
  obtain ⟨Y0, hY0⟩ := Infinite.exists_notMem_finset
    ((Finset.univ : Finset (M.Ty P × M.Ty P)).biUnion fun pr => (xPoly P pr.1 - xPoly P pr.2).roots.toFinset)
  refine ⟨Y0, fun ρ σ hne heq => hY0 ?_⟩
  have hp : xPoly P ρ - xPoly P σ ≠ 0 := fun h0 => hne (xPoly_inj P hP hTy (sub_eq_zero.1 h0))
  refine Finset.mem_biUnion.2 ⟨(ρ, σ), Finset.mem_univ _, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, IsRoot.def, eval_sub, eval_xPoly, eval_xPoly, heq, sub_self]
end Formalism.FourierDecayAlt.P.NFx3
