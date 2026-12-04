-- Prove2me | solution 1 for GlobalTheory.HubX.Check.one_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:03:30.762258+00:00
-- url     : https://prove2.me/submissions/d2c41003-25d0-463f-844d-436ba4081882

import Mathlib
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TorsionExponentCondition
import Theorems.hex_66.hex_b2.Thm_GlobalTheory_HubX_Check_one_le_Lg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open Classical
open GlobalTheory GlobalTheory.HubX GlobalTheory.HubX.Check
variable {D : D7}
namespace GlobalTheory.HubX.Check
theorem _root_.solution (L : SizeData₂ D) : 1 ≤ L.sc.b :=
  Real.one_le_exp (le_trans zero_le_one (one_le_Lg L))
end GlobalTheory.HubX.Check
