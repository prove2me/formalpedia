-- Prove2me | Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:49:59.915313+00:00
-- url     : https://prove2.me/theorems/7d40d335-fc7c-5430-bf52-64adc42e82f4
-- title:
--   Unimod GA
-- statement:
--   Definitions and structural lemmas for Unimod GA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/UnimodGA.lean

import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_bd.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PeterssonNormOfUpLift
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_e2.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_UnimodP
import Definitions.hex_ac.hex_d7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UJUnimod
import Definitions.hex_25.hex_12.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_AdUnimod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Fin
variable {D : D7} {V : HSp D} (fr : UI.Frames D V)
def jf (x : (UI.instV fr).Gf) : GA D V := UI.brg fr (1, x)
end Fin
end Formalism.IndefR.Eqv
end


