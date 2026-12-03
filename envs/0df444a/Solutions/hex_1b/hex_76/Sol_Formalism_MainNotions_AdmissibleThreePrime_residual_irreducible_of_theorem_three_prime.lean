-- Prove2me | solution 1 for Formalism.MainNotions.AdmissibleThreePrime.residual_irreducible_of_theorem_three_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:45:54.633468+00:00
-- url     : https://prove2.me/submissions/7d73b09b-fd52-446b-ab93-e8166e110013

import Mathlib
import Definitions.hex_7c.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleThreePrime
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
import Definitions.hex_b2.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_ResidualIrreducibleOfTheoremThreePrime
import Theorems.hex_04.hex_74.Thm_Formalism_MainNotions_AdmissibleThreePrime_theorem_three_prime_holds
import Theorems.hex_92.hex_07.Thm_Formalism_MainNotions_N_residual_irreducible_of_theorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.AdmissibleThreePrime
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace Formalism.MainNotions.AdmissibleThreePrime
theorem _root_.solution (D : D7) (h : Adm3p D) (hAN : SumRepresentations.adm5 D) (hBN : LitBNIrr (G D.host.E D.nd.Om))
    (hrho : GlobalDatumResidualRepCondition D) (hdz : GlobalDatumDepthZeroCondition D) : ResidualIrreducibleRankR D :=
  residual_irreducible_of_theorem D (theorem_three_prime_holds D h) hAN hBN hrho hdz
end Formalism.MainNotions.AdmissibleThreePrime
