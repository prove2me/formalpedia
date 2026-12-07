-- Prove2me | solution 1 for GlobalTheory.T.conclusionG5_of_local_duality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:59:08.92487+00:00
-- url     : https://prove2.me/submissions/950d5df4-f6c9-4b37-9f4e-7e7e6df5025e

import Mathlib
import Definitions.hex_09.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConclusionG5OfLocalDuality
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrvG5OfLocalDualityStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_02.hex_6f.Thm_GlobalTheory_LevelPlaces_local_conditions_at_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LocalFiniteness → LocalTateDuality → LocalEulerChar → ∀ D : D7, SumRepresentations.admitted D → RbEx D → SumRepresentations.ConclusionG5 D := by
  first | exact @GlobalTheory.LevelPlaces.local_conditions_at_level | exact GlobalTheory.LevelPlaces.local_conditions_at_level | (intros; apply GlobalTheory.LevelPlaces.local_conditions_at_level <;> assumption)
end _root_.GlobalTheory.T
