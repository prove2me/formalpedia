-- Prove2me | Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:26:29.332162+00:00
-- url     : https://prove2.me/theorems/c4fd9abe-023a-5584-bc26-902319f6542a
-- title:
--   Abs Ev Eq Prod Norm Zpow
-- statement:
--   Definitions and structural lemmas for Abs Ev Eq Prod Norm Zpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsEvEqProdNormZpow.lean

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntValuationNormEqSumResidueDegreeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
namespace GlobalTheory.UnrTate.completion_norms
open GroundTheory.Global.SemiLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.UnrTate.completion_norms
namespace GlobalTheory.UnrTate.completion_norms
end GlobalTheory.UnrTate.completion_norms
namespace GlobalTheory.UnrTate
open GroundTheory.Global.SemiLocal completion_norms
end GlobalTheory.UnrTate


