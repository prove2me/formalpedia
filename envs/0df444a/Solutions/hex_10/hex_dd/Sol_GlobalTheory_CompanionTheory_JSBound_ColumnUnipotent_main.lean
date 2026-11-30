-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:02:38.806187+00:00
-- url     : https://prove2.me/submissions/2d1e26eb-912b-44fe-a866-c2f0b5099cb9

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fa.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CMEqZeroOfNe
import Theorems.hex_28.hex_fa.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_inU_split
import Theorems.hex_84.hex_79.Thm_GlobalTheory_CompanionTheory_JSBound_ColumnUnipotent_inU_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent
namespace GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent
theorem _root_.solution : ColumnsUnipotent := by
  intro F _ _ _ _ _ _ μ _ ψ _ n k hk
  exact ⟨fun g hg => inU_split ψ hk g hg, fun g hg x => inU_conj ψ g hg x⟩
end GlobalTheory.CompanionTheory.JSBound.ColumnUnipotent
