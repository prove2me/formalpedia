-- Prove2me | Definitions.hex_55.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CstSmooth
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CstSmooth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:20:06.716073+00:00
-- url     : https://prove2.me/theorems/55b94aa7-1264-5741-aaad-59c6277751c6
-- title:
--   Cst Smooth
-- statement:
--   Definitions and structural lemmas for Cst Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CstSmooth.lean

import Mathlib
import Definitions.hex_7e.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_SemistableModelSemistable
import Definitions.hex_e2.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_HodgeTateFromSandwich
import Definitions.hex_aa.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_StmtPhi
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_IsFirstChernClassOfLineBundle
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_67.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsEtaleFirstChernUntwisted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry
namespace CrystallineSemistableComparison.Out
def CstSmooth : Prop := SmoothModelCrystalline ∧ DeRhamComparisonSmooth ∧ CrysPhi
def EtSideS : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K],
  EtSide (Model.Sm (l := l) (K := K))
def TopR : Prop := ∀ (l : ℕ) [Fact l.Prime], E.RIn l ∧ D.RIn l
def TopE : Prop := (∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)), E.EtMap l K) ∧ E.FirstChernUniqueEtale
def TopB : Prop := ∀ (l : ℕ) [Fact l.Prime], B.Main l ∧ B.Compat l ∧ B.CompatH l ∧ B.FirstChernCompatible l
def TopP : Prop := BocksteinBaseChangeP
def TopZ : Prop := GlueL ∧ GlueE ∧ GlueB ∧ BcrisPeriodFacts ∧ ResEx
def TopHT : Prop := HT.HodgeTateMapExists
end CrystallineSemistableComparison.Out


