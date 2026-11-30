-- Prove2me | Definitions.hex_83.hex_88.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweInj
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweInj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:22:42.231876+00:00
-- url     : https://prove2.me/theorems/8388a960-1481-59b0-9f33-363ab4e8dabf
-- title:
--   Howe Inj
-- statement:
--   Definitions and structural lemmas for Howe Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/HoweInj.lean

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweAvg
import Definitions.hex_f5.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4HoweTheory_InjMat
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4HoweTheory_HoweGroup
import Definitions.hex_12.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4HoweTheory_HoweChar
import Definitions.hex_48.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc UpperTheory.V.Z.Tf.L4
section
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ}
end


