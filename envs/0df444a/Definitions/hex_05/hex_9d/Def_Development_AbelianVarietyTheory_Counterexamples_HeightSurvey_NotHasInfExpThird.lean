-- Prove2me | Definitions.hex_05.hex_9d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird
-- name    : Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:50:02.722397+00:00
-- url     : https://prove2.me/theorems/059d5b26-508a-4284-a300-4437375e5592
-- title:
--   Not Has Inf Exp Third
-- statement:
--   Definitions and structural lemmas for Not Has Inf Exp Third, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/NotHasInfExpThird.lean

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
namespace GlobalTheory.VolHeckeCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.VolHeckeCheck
end


