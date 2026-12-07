-- Prove2me | solution 1 for Formalism.MainNotions.AdmissibleThreePrime.residual_irreducible_of_theorem_three_prime_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:07:27.37859+00:00
-- url     : https://prove2.me/submissions/ed509ebf-d7a3-42bc-b215-2c51b56e2fd8

import Definitions.hex_b2.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_ResidualIrreducibleOfTheoremThreePrime
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_55.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TheoremThreePrimeStatement
import Definitions.hex_4b.hex_bd.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TheoremThreePrimeHolds
import Definitions.hex_22.hex_c1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ResidualIrreducibleOfTheoremThreePrime
import Theorems.hex_c9.hex_a8.Thm_Formalism_MainNotions_AdmissibleThreePrime_theorem_three_prime_holds_alt_alt
import Theorems.hex_92.hex_07.Thm_Formalism_MainNotions_N_residual_irreducible_of_theorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.AdmissibleThreePrime
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace Formalism.MainNotions.AdmissibleThreePrime
theorem _root_.solution (D : D7) (h : _root_.Formalism.MainNotions.AdmissibleThreePrime.Adm3PVariant D) (hAN : SumRepresentations.adm5 D) (hBN : LitBNIrr (Formalism.ConjugateSelfDual.G D.host.E D.nd.Om))
    (hrho : GlobalDatumResidualRepCondition D) (hdz : GlobalDatumDepthZeroCondition D) : ResidualIrreducibleRankR D :=
  residual_irreducible_of_theorem D (_root_.Formalism.MainNotions.AdmissibleThreePrime.theorem_three_prime_holds_alt_alt D h) hAN hBN hrho hdz
end Formalism.MainNotions.AdmissibleThreePrime
