-- Prove2me | Definitions.hex_e0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFunctionalEqOfAgreeBadPlacesAllSteps
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFunctionalEqOfAgreeBadPlacesAllSteps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:29:12.030609+00:00
-- url     : https://prove2.me/theorems/e0e2cc42-2487-571f-892f-68a0b3d9d432
-- title:
--   Chart Functional Eq Of Agree Bad Places All Steps
-- statement:
--   Definitions and structural lemmas for Chart Functional Eq Of Agree Bad Places All Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartFunctionalEqOfAgreeBadPlacesAllSteps.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_12.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionLatticeVectorLocalMemDualBaseCompletionStatement
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TwV.FnlAwayCpl
section Loc
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Loc
section Pull
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
end Pull
end GlobalTheory.TwV.FnlAwayCpl
namespace GlobalTheory.TwV.FnlAwayCpl
section Z
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {N : ℕ}
end Z
end GlobalTheory.TwV.FnlAwayCpl
namespace GlobalTheory.TwV.FnlAwayCpl
end GlobalTheory.TwV.FnlAwayCpl
namespace GlobalTheory.TwV
open Formalism.L2.Forms
end GlobalTheory.TwV


