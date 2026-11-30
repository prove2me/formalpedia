-- Prove2me | solution 1 for GlobalTheory.Harm.letterEquiv_symm_xVar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:42:59.665296+00:00
-- url     : https://prove2.me/submissions/150c3ed4-5295-4e12-bccf-6c0a547dfed9

import Mathlib
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjEmbRt
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory GlobalTheory.Harm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (H : Tor.Host E)
variable {H} (D : Tor.Datum H)
variable (n : ℕ)
variable {D n}
namespace GlobalTheory.Harm
theorem _root_.solution (t : HostType H) (a : Fin D.p) (k : Fin n) :
    (letterEquiv D n).symm (xVar t a k) =
      Tor.letter t.1 a k (a.isLt.trans_eq (mult_of_mem D t.2).symm) := rfl
end GlobalTheory.Harm
