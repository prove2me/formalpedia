-- Prove2me | solution 2 for GlobalTheory.GL_exists_perm_rows_leading_minors_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:46:26.055922+00:00
-- url     : https://prove2.me/submissions/6bed0d72-c279-445c-850e-b1401ea46f31

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_cb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermRowsLeadingMinorsNeZeroOfDetNeZero
import Theorems.hex_f6.hex_b4.Thm_GlobalTheory_exists_perm_rows_leading_minors_ne_zero_of_det_ne_zero
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (K : Type) [Field K] (N : ℕ) (g : GL (Fin N) K), ∃ w : Equiv.Perm (Fin N),
      ∀ (k : ℕ) (hk : k ≤ N),
        ((g.1.submatrix w id).submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by
  intro K _ N g
  exact exists_perm_rows_leading_minors_ne_zero_of_det_ne_zero K N g.1
    (Matrix.GeneralLinearGroup.det_ne_zero g)
end GlobalTheory
