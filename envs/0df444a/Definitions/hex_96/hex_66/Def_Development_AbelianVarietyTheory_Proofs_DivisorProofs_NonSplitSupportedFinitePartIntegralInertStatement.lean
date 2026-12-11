-- Prove2me | Definitions.hex_96.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonSplitSupportedFinitePartIntegralInertStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonSplitSupportedFinitePartIntegralInertStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T06:11:49.316194+00:00
-- url     : https://prove2.me/theorems/96664882-e8c0-5994-9ba3-4919ae321f3a
-- title:
--   Non Split Supported Finite Part Integral Inert Statement
-- statement:
--   Definitions and structural lemmas for Non Split Supported Finite Part Integral Inert Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonSplitSupportedFinitePartIntegralInertStatement.lean

import Mathlib
import Definitions.hex_ac.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonSplitSupportedFinitePartIntegralInert
import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Definitions.hex_25.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryCharacterTrivialAtNonsplitPlace
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_27.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimeIffNonSplitPlaceIdempotent
import Definitions.hex_a9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicPointUnitaryGroupGramOne
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Definitions.hex_bd.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCosetIndicatorReadingSphericalOffModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


