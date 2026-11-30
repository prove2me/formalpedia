-- Prove2me | Definitions.hex_1d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajAtAddRight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajAtAddRight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:57.156934+00:00
-- url     : https://prove2.me/theorems/1d933958-8f1d-508e-a03c-827c9b4f9590
-- title:
--   Maj At Add Right
-- statement:
--   Definitions and structural lemmas for Maj At Add Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MajAtAddRight.lean

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt
namespace GlobalTheory.CutNum
open Module Formalism.HermitianLatticesTheory
section Maj
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
  (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K)
end Maj
end GlobalTheory.CutNum


