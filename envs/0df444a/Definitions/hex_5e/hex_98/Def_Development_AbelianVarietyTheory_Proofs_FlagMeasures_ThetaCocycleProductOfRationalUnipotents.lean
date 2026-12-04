-- Prove2me | Definitions.hex_5e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaCocycleProductOfRationalUnipotents
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaCocycleProductOfRationalUnipotents
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T18:25:44.928892+00:00
-- url     : https://prove2.me/theorems/5e98cc14-b1aa-5cc4-97bc-0559d105f73c
-- title:
--   Theta Cocycle Product Of Rational Unipotents
-- statement:
--   Definitions and structural lemmas for Theta Cocycle Product Of Rational Unipotents, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaCocycleProductOfRationalUnipotents.lean

import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocOf
import Definitions.hex_2c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeSpanEInfToO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DcosetCompl
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
end Gen
end GlobalTheory.DcosetCompl
namespace GlobalTheory.DcosetCompl
section Flags
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
end Flags
end GlobalTheory.DcosetCompl
namespace GlobalTheory.DcosetCompl
section Main
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
end Main
end GlobalTheory.DcosetCompl
namespace GlobalTheory.DcosetCompl
end GlobalTheory.DcosetCompl


