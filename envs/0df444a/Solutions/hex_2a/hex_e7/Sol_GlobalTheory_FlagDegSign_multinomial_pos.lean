-- Prove2me | solution 1 for GlobalTheory.FlagDegSign.multinomial_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:42:08.147503+00:00
-- url     : https://prove2.me/submissions/36b69121-1a2d-4718-b6e7-d2977083df29

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreePosRegularDominant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagDegSign
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]
namespace GlobalTheory.FlagDegSign
theorem _root_.solution :
    (0 : ℝ) < ((permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))).multinomial : ℝ) := by
  rw [Finsupp.multinomial_eq]
  exact_mod_cast Nat.multinomial_pos _ _
end GlobalTheory.FlagDegSign
