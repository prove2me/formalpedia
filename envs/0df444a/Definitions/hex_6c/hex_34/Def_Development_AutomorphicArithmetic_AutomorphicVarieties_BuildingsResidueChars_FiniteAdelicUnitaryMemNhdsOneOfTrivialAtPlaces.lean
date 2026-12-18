-- Prove2me | Definitions.hex_6c.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteAdelicUnitaryMemNhdsOneOfTrivialAtPlaces
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteAdelicUnitaryMemNhdsOneOfTrivialAtPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T10:38:55.212685+00:00
-- url     : https://prove2.me/theorems/6c34ba13-9d15-5158-ac33-4db69b9650ab
-- title:
--   Finite Adelic Unitary Mem Nhds One Of Trivial At Places
-- statement:
--   Definitions and structural lemmas for Finite Adelic Unitary Mem Nhds One Of Trivial At Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FiniteAdelicUnitaryMemNhdsOneOfTrivialAtPlaces.lean

import Mathlib
import Definitions.hex_c0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdmissibleLocalComponentDefiniteUnitary
import Definitions.hex_ce.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_GlobFixed
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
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


