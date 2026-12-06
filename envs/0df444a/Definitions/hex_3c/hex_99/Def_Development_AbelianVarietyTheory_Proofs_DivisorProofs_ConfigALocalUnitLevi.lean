-- Prove2me | Definitions.hex_3c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalUnitLevi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalUnitLevi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:30:42.321821+00:00
-- url     : https://prove2.me/theorems/3c997222-e015-5c81-8617-bcceefe842f1
-- title:
--   Config ALocal Unit Levi
-- statement:
--   Definitions and structural lemmas for Config ALocal Unit Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalUnitLevi.lean

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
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
namespace GlobalTheory.VacShift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.VacShift
namespace GlobalTheory.VacShift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.VacShift
namespace GlobalTheory.VacShift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.VacShift


