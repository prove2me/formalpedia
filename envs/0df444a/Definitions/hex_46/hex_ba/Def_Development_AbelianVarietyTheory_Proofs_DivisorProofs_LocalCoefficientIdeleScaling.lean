-- Prove2me | Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientIdeleScaling
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientIdeleScaling
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:45:31.097743+00:00
-- url     : https://prove2.me/theorems/46bacf04-e265-57d8-9bf3-38f9a060e396
-- title:
--   Local Coefficient Idele Scaling
-- statement:
--   Definitions and structural lemmas for Local Coefficient Idele Scaling, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCoefficientIdeleScaling.lean

import Mathlib
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct GlobalTheory.VacAny
open Matrix
noncomputable section
namespace GlobalTheory.LocPair
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.LocPair


