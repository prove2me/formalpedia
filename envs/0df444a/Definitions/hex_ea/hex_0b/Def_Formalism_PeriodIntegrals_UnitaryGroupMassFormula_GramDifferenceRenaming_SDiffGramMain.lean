-- Prove2me | Definitions.hex_ea.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramDifferenceRenaming_SDiffGramMain
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramDifferenceRenaming_SDiffGramMain
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-25T11:37:22.529949+00:00
-- url     : https://prove2.me/theorems/ea0bff15-31fe-4a14-8bcc-1b3786efb23b
-- title:
--   SDiff Gram Main
-- statement:
--   Definitions and structural lemmas for SDiff Gram Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramDifferenceRenaming/SDiffGramMain.lean

import Definitions.hex_dd.hex_82.Def_Formalism_PeriodIntegrals_SDiffGram
import Definitions.hex_75.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramDifferenceRenaming_RenGramRhs
import Theorems.hex_b1.hex_da.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_good_add
import Theorems.hex_95.hex_90.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_good_sub
import Theorems.hex_13.hex_ed.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_simeq_iff_good
import Theorems.hex_70.hex_71.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_X
import Theorems.hex_f6.hex_de.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_be
import Theorems.hex_6b.hex_95.Thm_PI_UnitaryGroupMassFormula_PhDualGram_simeq_ren

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace PI.UnitaryGroupMassFormula.SDiffGram
open PI.FglGram MvPowerSeries
open PI.UnitaryGroupMassFormula.PhDualGram (ren ren_X simeq_ren ren_be)
open PI.UnitaryGroupMassFormula.CubeRelationOfParallelogram (Good simeq_iff_good good_add good_sub)
variable {p : ℕ} [Fact p.Prime] {l ex ph : PowerSeries ℂ_[p]}
end PI.UnitaryGroupMassFormula.SDiffGram
end


