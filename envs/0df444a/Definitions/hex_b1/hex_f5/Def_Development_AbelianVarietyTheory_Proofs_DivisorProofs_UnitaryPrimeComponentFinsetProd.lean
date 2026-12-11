-- Prove2me | Definitions.hex_b1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPrimeComponentFinsetProd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPrimeComponentFinsetProd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T21:38:24.069892+00:00
-- url     : https://prove2.me/theorems/b1f5b6f6-23cf-5f4a-a110-d56643528597
-- title:
--   Unitary Prime Component Finset Prod
-- statement:
--   Definitions and structural lemmas for Unitary Prime Component Finset Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryPrimeComponentFinsetProd.lean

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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.NormSum.VacInt.PartFin
open GlobalTheory.NormSum.VacInt
section Cut
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
end Cut
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.NormSum.VacInt.PartFin


