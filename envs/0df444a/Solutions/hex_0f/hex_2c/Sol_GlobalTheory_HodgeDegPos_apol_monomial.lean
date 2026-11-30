-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.apol_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:22:35.654395+00:00
-- url     : https://prove2.me/submissions/0b6dcb92-d7d1-4248-b8db-f16664825282

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {S : Type} [Fintype S] [DecidableEq S]
omit [DecidableEq S]
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution (P : MvPolynomial S ℝ) (m : S →₀ ℕ) (c : ℝ) :
    apol P (monomial m c) = c * (facM m * P.coeff m) := by
  have : (monomial m c : MvPolynomial S ℝ) = c • basisMonomials S ℝ m := by
    simp [coe_basisMonomials, smul_monomial]
  rw [this, map_smul, apol, Module.Basis.constr_basis, smul_eq_mul]
end GlobalTheory.HodgeDegPos
