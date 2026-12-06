-- Prove2me | Definitions.hex_a8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MMPreservesHM
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MMPreservesHM
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:52:17.89752+00:00
-- url     : https://prove2.me/theorems/a84e18ce-e2ad-526b-b517-6215b596a2a2
-- title:
--   MMPreserves HM
-- statement:
--   Definitions and structural lemmas for MMPreserves HM, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/MMPreservesHM.lean

import Mathlib
import Definitions.hex_29.hex_14.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DSApply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped TensorProduct SchwartzMap LineDeriv ContDiff Matrix Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CompanionTheory.Ar.RT.Lie
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.RT.Lie
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.CompanionTheory.Ar.RT.Lie
end


