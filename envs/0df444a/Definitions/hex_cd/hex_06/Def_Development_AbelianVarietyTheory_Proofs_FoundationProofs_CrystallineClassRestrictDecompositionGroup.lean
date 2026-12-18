-- Prove2me | Definitions.hex_cd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineClassRestrictDecompositionGroup
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineClassRestrictDecompositionGroup
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T09:50:18.919689+00:00
-- url     : https://prove2.me/theorems/cd06d24b-94d0-5b9f-b339-8c0507c9bd20
-- title:
--   Crystalline Class Restrict Decomposition Group
-- statement:
--   Definitions and structural lemmas for Crystalline Class Restrict Decomposition Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CrystallineClassRestrictDecompositionGroup.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_bc.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fCoef
import Definitions.hex_46.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsNeOne
import Definitions.hex_82.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Matrix
namespace GlobalTheory.Ord2
end GlobalTheory.Ord2


