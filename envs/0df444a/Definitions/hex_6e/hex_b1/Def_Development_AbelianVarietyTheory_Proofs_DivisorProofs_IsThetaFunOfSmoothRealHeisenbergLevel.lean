-- Prove2me | Definitions.hex_6e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunOfSmoothRealHeisenbergLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunOfSmoothRealHeisenbergLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T23:01:55.373663+00:00
-- url     : https://prove2.me/theorems/6eb1ab86-0700-559f-b6c1-5d732e70cdd2
-- title:
--   Is Theta Fun Of Smooth Real Heisenberg Level
-- statement:
--   Definitions and structural lemmas for Is Theta Fun Of Smooth Real Heisenberg Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsThetaFunOfSmoothRealHeisenbergLevel.lean

import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_80.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCMStatement
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtZeroHeisenbergCMRealLineTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
noncomputable section
namespace GlobalTheory.ThetaOfSmF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.ThetaOfSmF
end


