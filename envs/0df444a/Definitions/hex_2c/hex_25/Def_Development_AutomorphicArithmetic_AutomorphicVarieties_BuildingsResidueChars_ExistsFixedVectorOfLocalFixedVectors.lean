-- Prove2me | Definitions.hex_2c.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFixedVectorOfLocalFixedVectors
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFixedVectorOfLocalFixedVectors
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T10:50:23.541439+00:00
-- url     : https://prove2.me/theorems/2c25a7c4-6158-5624-a3d4-0846b963a455
-- title:
--   Exists Fixed Vector Of Local Fixed Vectors
-- statement:
--   Definitions and structural lemmas for Exists Fixed Vector Of Local Fixed Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsFixedVectorOfLocalFixedVectors.lean

import Mathlib
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_8c.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFixedVectorInLocallyStableSubspace
import Definitions.hex_6c.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteAdelicUnitaryMemNhdsOneOfTrivialAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.BasicNotions
open scoped TensorProduct


