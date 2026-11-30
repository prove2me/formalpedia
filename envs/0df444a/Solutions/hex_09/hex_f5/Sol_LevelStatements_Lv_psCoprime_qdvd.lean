-- Prove2me | solution 1 for LevelStatements.Lv.psCoprime_qdvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:44:16.642891+00:00
-- url     : https://prove2.me/submissions/2123fa07-2500-4a11-ae0c-45dd02b7a76c

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_39.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCoprimeDvdSub
import Theorems.hex_69.hex_7d.Thm_LevelStatements_Lv_psCoprime_dvdSub
import Theorems.hex_6e.hex_99.Thm_LevelStatements_Lv_psCoprime_cc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries IsLocalRing
namespace LevelStatements.Lv
theorem _root_.solution {O : Type} [CommRing O] (l : ℕ) (φ : PowerSeries O →ₐ[O] PowerSeries O)
    (h : (X * (X + C (l : O)) : PowerSeries O) ∣ φ X) (t : ℕ) :
    (X + C (l : O) : PowerSeries O) ∣ (⇑φ)^[t + 1] (X + C (l : O)) - C (l : O) := by
  rw [Function.iterate_succ_apply']
  have h1 := psCoprime_dvdSub l φ h ((⇑φ)^[t] (X + C (l : O)))
  rw [psCoprime_cc l φ h t] at h1
  exact dvd_trans (dvd_mul_left _ _) h1
end LevelStatements.Lv
