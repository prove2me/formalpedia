-- Prove2me | solution 1 for UpperTheory.KStar.exists_cycZ_pow_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:36:01.228458+00:00
-- url     : https://prove2.me/submissions/c7718c0d-5029-468d-9c2b-7484333d7d8f

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_fc.hex_1c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_NuBasic
import Definitions.hex_3a.hex_69.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_TotientLeOfCycPowEqOne
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Theorems.hex_f3.hex_25.Thm_UpperTheory_KStar_r_odd
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b6.hex_38.Thm_KStar_Tree_exists_cyc_pow_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen
open UpperTheory UpperTheory.KStar
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N) (i : X.Tw)
namespace UpperTheory.KStar
theorem _root_.solution : ∃ g : GE N, cycZ D.host.E N.Om (X.l i) g ^ (D.R.t * D.R.r) ≠ 1 :=
  _root_.KStar.Tree.exists_cyc_pow_ne_one (X.l i) D.host.E N.Om _ (D.R.t_odd.mul (r_odd D.R)).pos.ne'
end UpperTheory.KStar
