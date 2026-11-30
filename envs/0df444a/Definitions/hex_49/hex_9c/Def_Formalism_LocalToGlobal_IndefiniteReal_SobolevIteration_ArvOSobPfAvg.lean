-- Prove2me | Definitions.hex_49.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAvg
-- name    : Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAvg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T20:44:10.693153+00:00
-- url     : https://prove2.me/theorems/499c9c94-e533-51cb-8567-864d377e2b31
-- title:
--   Arv OSob Pf Avg
-- statement:
--   Definitions and structural lemmas for Arv OSob Pf Avg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfAvg.lean

import Definitions.hex_96.hex_36.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ContOnPIterAvgTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
namespace Formalism.IndefR.Tow.SobPf
namespace Avg
variable {X F : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup F]
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end Avg
end Formalism.IndefR.Tow.SobPf
end


