-- Prove2me | Definitions.hex_04.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GrowthMod
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GrowthMod
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T08:31:03.429653+00:00
-- url     : https://prove2.me/theorems/04201728-fc11-5d78-b167-be00f7172982
-- title:
--   Growth Mod
-- statement:
--   Definitions and structural lemmas for Growth Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GrowthMod.lean

import Definitions.hex_5b.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousPsiT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def finOnly (V : HSp D) (x : GA D V) : GA D V := (infOnly D V x)⁻¹ * x
end Formalism.IndefR.Eqv
end


