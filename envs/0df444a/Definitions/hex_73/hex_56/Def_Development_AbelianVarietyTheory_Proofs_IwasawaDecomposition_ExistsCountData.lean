-- Prove2me | Definitions.hex_73.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCountData
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCountData
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:10:35.171055+00:00
-- url     : https://prove2.me/theorems/73560511-4635-5410-a9ab-419a54c5cec7
-- title:
--   Exists Count Data
-- statement:
--   Definitions and structural lemmas for Exists Count Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCountData.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
import Definitions.hex_ac.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicInstanceExistsFundamentalDomain
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRightTranslation
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsWeakIntegralOfStronglyContinuous
import Definitions.hex_e8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCompleteDense
import Definitions.hex_20.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CharFnLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField Matrix
open scoped InnerProductSpace ComplexOrder Classical
namespace GlobalTheory.Mem.RowsBundle
section Infl
variable {I : AutInst} {g : ℕ} {Q : Type} [Group Q] (ρ : Red I g Q)
end Infl
section Tens
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
end Tens
end GlobalTheory.Mem.RowsBundle


