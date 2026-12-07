-- Prove2me | solution 1 for UpperTheory.V.Tower.class_norm_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:56:55.95933+00:00
-- url     : https://prove2.me/submissions/7812fe73-1fc9-42bb-80e1-d214474905e1

import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_39.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_FnCycMap
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_95.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalQuot
import Definitions.hex_4c.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_IdealNormClassCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
open scoped nonZeroDivisors
open UpperTheory UpperTheory.V UpperTheory.V.Tower
variable (K : Type) {K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
namespace UpperTheory.V.Tower
theorem _root_.solution (I : (Ideal (𝓞 K'))⁰) : clNorm K (ClassGroup.mk0 I) = ClassGroup.mk0 (idNorm K I) := norm_function_mk K I
end UpperTheory.V.Tower
