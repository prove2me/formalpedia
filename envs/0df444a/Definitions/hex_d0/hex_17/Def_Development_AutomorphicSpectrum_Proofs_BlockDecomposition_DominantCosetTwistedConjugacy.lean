-- Prove2me | Definitions.hex_d0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCosetTwistedConjugacy
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCosetTwistedConjugacy
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:50:54.436936+00:00
-- url     : https://prove2.me/theorems/d0176dd7-2cda-5e11-b8f4-1f349ada85db
-- title:
--   Dominant Coset Twisted Conjugacy
-- statement:
--   Definitions and structural lemmas for Dominant Coset Twisted Conjugacy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantCosetTwistedConjugacy.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_29.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteria
import Definitions.hex_56.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagRigid
import Definitions.hex_37.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightExponentStrictlyAntitone
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_0f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagTMemIwGL
import Definitions.hex_05.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriOrbitalSupport
import Definitions.hex_a9.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CptPartEqInf
import Definitions.hex_a9.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactElementEigenvaluesUnits
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.SuppCent
end GlobalTheory.CompanionTheory.SuppCent


