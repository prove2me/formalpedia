-- Prove2me | Definitions.hex_89.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelUpper
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelUpper
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:38:59.864717+00:00
-- url     : https://prove2.me/theorems/89cc1afb-1be1-5a25-90c5-c75c8000cfdd
-- title:
--   Model Upper
-- statement:
--   Definitions and structural lemmas for Model Upper, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ModelUpper.lean

import Definitions.hex_50.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelSigns
import Definitions.hex_ed.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GradedModelSpansCotOfRigidWeights
import Definitions.hex_83.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ModelIdealFinitenessOfWeightZeroFinite
import Definitions.hex_c2.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GradedModelPointConditionOfPtHyp
import Definitions.hex_56.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_GradedModelDerivationConditionOfPtHyp
import Definitions.hex_95.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ConjTor
import Definitions.hex_38.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_NormO
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV
section Act
variable {O A K : Type} [CommRing O] [CommRing A] [Algebra O A] (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]
  [Field K] [Algebra O K]
end Act


