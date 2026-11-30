-- Prove2me | Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T03:51:18.437634+00:00
-- url     : https://prove2.me/theorems/9cdae839-abb8-5c18-baef-1af24ee00952
-- title:
--   Chebotarev Degree One
-- statement:
--   Definitions and structural lemmas for Chebotarev Degree One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChebotarevDegreeOne.lean

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_ab.hex_2d.Def_ReciprocityTheory_GaloisValuations_GlobalA
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_fe.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimeDvdSubOneCyclotomicIrreducibleOverStatement
import Definitions.hex_5a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicCrossingFieldDecidingFrobeniusStatement
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFrobRestrictScalarsOfPrimeAbsNormStatement
import Definitions.hex_17.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimeAbsNormEqOfIrreducibleCyclotomicStatement
import Definitions.hex_2c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlacesInertiaNotFixingFiniteExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace GlobalTheory.Published
end GlobalTheory.Published
end


