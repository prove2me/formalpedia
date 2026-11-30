-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.sub_dvd_sub_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:53:45.431933+00:00
-- url     : https://prove2.me/submissions/a2f884cb-ccd4-4582-8708-03c80d1ebcab

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible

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
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallDiv
variable {σ : Type} [DecidableEq σ]
namespace GlobalTheory.FlagPoly.WallDiv
theorem _root_.solution (a b : σ) (Q : MvPolynomial σ ℝ) :
    (X a - X b : MvPolynomial σ ℝ) ∣ Q - rename (Function.update id a b) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have := dvd_add hp hq
    rw [map_add]; convert this using 1; ring
  | mul_X p i hp =>
    rw [map_mul, rename_X]
    have h2 : (X a - X b : MvPolynomial σ ℝ) ∣ X i - X (Function.update id a b i) := by
      by_cases h : i = a
      · subst h; simp
      · simp [h]
    have := dvd_add (hp.mul_right (X i)) (h2.mul_left (rename (Function.update id a b) p))
    convert this using 1; ring
end GlobalTheory.FlagPoly.WallDiv
