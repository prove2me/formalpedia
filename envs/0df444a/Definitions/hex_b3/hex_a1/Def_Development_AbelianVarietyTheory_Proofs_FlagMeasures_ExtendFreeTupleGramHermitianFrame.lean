-- Prove2me | Definitions.hex_b3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendFreeTupleGramHermitianFrame
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendFreeTupleGramHermitianFrame
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:56:29.686804+00:00
-- url     : https://prove2.me/theorems/b3a1bb23-425f-5670-a2ba-a493836365ce
-- title:
--   Extend Free Tuple Gram Hermitian Frame
-- statement:
--   Definitions and structural lemmas for Extend Free Tuple Gram Hermitian Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExtendFreeTupleGramHermitianFrame.lean

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_b4.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVSec
import Definitions.hex_61.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfSS
import Definitions.hex_7f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardFrameGramDetNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
namespace GlobalTheory.FrameExtend
section Alg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
end Alg
end GlobalTheory.FrameExtend


