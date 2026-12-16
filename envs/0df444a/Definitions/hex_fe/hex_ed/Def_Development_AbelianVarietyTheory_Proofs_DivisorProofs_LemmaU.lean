-- Prove2me | Definitions.hex_fe.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LemmaU
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LemmaU
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T13:25:44.358963+00:00
-- url     : https://prove2.me/theorems/feed9ee2-e01e-55c0-839c-ca0ffa3a5f7b
-- title:
--   Lemma U
-- statement:
--   Definitions and structural lemmas for Lemma U, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LemmaU.lean

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_0c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprimeLt
import Definitions.hex_cc.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeLtStatement
import Definitions.hex_ce.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuousStatement
import Definitions.hex_12.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalUnitLeviStatement
import Definitions.hex_7e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitIntegralAtPlaceForConfigurationStatement
import Definitions.hex_14.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAIdeleUnitIntegralIdentityStatement
import Definitions.hex_01.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesSphericalVacuumVectorStatement
import Definitions.hex_83.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitIndicatorIntegralValueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped GlobalTheory.VacAny
namespace GlobalTheory.UnrLocA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.UnrLocA
end


