-- Prove2me | Definitions.hex_53.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GrowthNorm
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GrowthNorm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:39:31.904235+00:00
-- url     : https://prove2.me/theorems/53c0a83c-7e01-5a91-8e37-a78657cd8a73
-- title:
--   Growth Norm
-- statement:
--   Definitions and structural lemmas for Growth Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GrowthNorm.lean

import Definitions.hex_d9.hex_9a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaGrowthRatNorm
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
end Formalism.IndefR.Eqv
end


