-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.facM_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:57:37.670087+00:00
-- url     : https://prove2.me/submissions/d935a186-eb14-43a2-9a0c-d2d9bd299981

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
theorem _root_.solution (m : S →₀ ℕ) : 0 < facM m :=
  Finset.prod_pos fun s _ => by exact_mod_cast Nat.factorial_pos _
end GlobalTheory.HodgeDegPos
