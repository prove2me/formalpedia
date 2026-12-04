-- Prove2me | Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColsSharpDictionary
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColsSharpDictionary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:50:31.280323+00:00
-- url     : https://prove2.me/theorems/bd624a6d-1373-52f2-a423-01a01ae688fe
-- title:
--   Cols Sharp Dictionary
-- statement:
--   Definitions and structural lemmas for Cols Sharp Dictionary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ColsSharpDictionary.lean

import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
namespace GlobalTheory.St
section Abstract
open Formalism.L2.SG.ColsDim
end Abstract
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.St
end


