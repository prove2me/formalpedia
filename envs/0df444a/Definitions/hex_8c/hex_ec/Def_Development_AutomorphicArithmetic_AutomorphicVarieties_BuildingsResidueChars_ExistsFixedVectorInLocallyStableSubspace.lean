-- Prove2me | Definitions.hex_8c.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFixedVectorInLocallyStableSubspace
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFixedVectorInLocallyStableSubspace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T10:28:52.200462+00:00
-- url     : https://prove2.me/theorems/8cecbde5-aedd-5cab-bbe7-c619219764fd
-- title:
--   Exists Fixed Vector In Locally Stable Subspace
-- statement:
--   Definitions and structural lemmas for Exists Fixed Vector In Locally Stable Subspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsFixedVectorInLocallyStableSubspace.lean

import Mathlib
import Definitions.hex_c0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdmissibleLocalComponentDefiniteUnitary
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactor
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_6f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParametersUnramifiedUnitary
import Definitions.hex_ce.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_GlobFixed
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


