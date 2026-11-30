-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.StdChar.stdChar_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:17:17.084464+00:00
-- url     : https://prove2.me/submissions/09e2a92b-83d5-41a4-ab89-58a107d355d3

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_da.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.StdChar
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.Core.StdChar
theorem _root_.solution (x : A F) : stdChar F x = charFun F x := rfl
end GlobalTheory.CompanionTheory.SW.Core.StdChar
