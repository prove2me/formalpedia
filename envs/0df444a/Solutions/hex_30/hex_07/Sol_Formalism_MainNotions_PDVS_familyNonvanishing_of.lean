-- Prove2me | solution 1 for Formalism.MainNotions.PDVS.familyNonvanishing_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:34:15.225786+00:00
-- url     : https://prove2.me/submissions/7e48b93e-194f-4a0a-a860-430dd87517b5

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Theorems.hex_8d.hex_6d.Thm_Formalism_MainNotions_PDVS_stmt2c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVS
open Formalism.BasicNotions MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] Loc2.gaGrp Loc2.msQ
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.PDVS
theorem _root_.solution (UF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Loc2 (Fm.D x i) (Fm.ex x hx i).th) (h : Conclusion2Family Fm UF)
    (hp : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ThetaPositivityCondition (Fm.D x i) (Fm.ex x hx i).th)
    (hb : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), adm2b (UF x hx i))
    (hc : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), adm2c (UF x hx i)) : familyNonvanishing Fm :=
  fun x hx i => stmt2c (UF x hx i) (h x hx i) (hp x hx i) (hb x hx i) (hc x hx i)
end Formalism.MainNotions.PDVS
