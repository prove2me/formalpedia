-- Prove2me | solution 1 for GlobalTheory.VolHeckeCheck.one_hecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:32:33.713168+00:00
-- url     : https://prove2.me/submissions/7edab951-d33c-4130-b868-c1eb3bec2b8b

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_05.hex_9d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird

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
open GlobalTheory GlobalTheory.VolHeckeCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolHeckeCheck
theorem _root_.solution (D : D7) : IsHeckeChar D 1 ∧ UnramEverywhere D 1 :=
  ⟨⟨continuous_const, fun _ => rfl⟩, fun _ _ _ _ => rfl⟩
end GlobalTheory.VolHeckeCheck
