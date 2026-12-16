-- Prove2me | Definitions.hex_5b.hex_88.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_IntOfOff
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_IntOfOff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:47:10.469993+00:00
-- url     : https://prove2.me/theorems/5b88d4dd-f770-5896-b053-93ecb26e7345
-- title:
--   Int Of Off
-- statement:
--   Definitions and structural lemmas for Int Of Off, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/IntOfOff.lean

import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_54.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_Decomp
import Definitions.hex_96.hex_eb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CommuteTheta
import Definitions.hex_eb.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasurableSetIntF
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.PRep Formalism.BasicNotions
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.TP
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {X : Spc F E n} {v : Pl F}
end
end UpperTheory.TP
end


