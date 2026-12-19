-- Prove2me | Definitions.hex_cb.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_AutOf4W
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_AutOf4W
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T04:08:30.522041+00:00
-- url     : https://prove2.me/theorems/cbc69d6d-e24b-5698-99ae-c06f07204849
-- title:
--   Aut Of4 W
-- statement:
--   Definitions and structural lemmas for Aut Of4 W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/PrimeIndexConstruction/AutOf4W.lean

import Definitions.hex_6c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_RankFourAutomorphyOfTensor
import Definitions.hex_8a.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_AutOf4Of
import Definitions.hex_e4.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_OverOf4
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_14.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_GoodOf4
import Definitions.hex_f1.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_IrrIff
import Definitions.hex_81.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IntegralityOfNormCoefficients
import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3 UpperTheory.V.Cu


