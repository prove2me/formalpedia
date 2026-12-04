-- Prove2me | Definitions.hex_ac.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DsigWSubAvg
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DsigWSubAvg
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:45:14.900102+00:00
-- url     : https://prove2.me/theorems/aca965f0-7387-5d84-aaed-42b57a2b10a7
-- title:
--   Dsig WSub Avg
-- statement:
--   Definitions and structural lemmas for Dsig WSub Avg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DsigWSubAvg.lean

import Mathlib
import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Definitions.hex_cf.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsHaarProbabilityMaxCompactHermitianStatement
import Definitions.hex_7a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRealTraceBumpPowFiniteTranslationStablePoStatement
import Definitions.hex_b4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralTranslateFamilyIsKFiniteHermitianStatement
import Definitions.hex_a5.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtDerivedActionMaxCompactAverageStatement
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRealTraceBumpPeakPropertiesStatement
import Definitions.hex_d4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoIntegralNormalisedPowPeakStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
noncomputable section
namespace GlobalTheory.KFinAvg
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}
end GlobalTheory.KFinAvg


