-- Prove2me | solution 1 for Formalism.IndefR.Fin.Four.integ_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T10:10:31.378476+00:00
-- url     : https://prove2.me/submissions/b578129f-2c86-4c47-a5e9-8eb963f29a54

import Mathlib
import Definitions.hex_3c.hex_2d.Def_Lemmata_MiscLemmasC_Imports
import Definitions.hex_af.hex_0b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SmulSubMulLe
import Theorems.hex_2d.hex_ad.Thm_Formalism_IndefR_Fin_Four_integ_eq
import Theorems.hex_c8.hex_02.Thm_Formalism_IndefR_Fin_Four_IsInv_congr
import Theorems.hex_56.hex_36.Thm_Formalism_IndefR_Fin_Four_avg_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Four
variable {W : Type*} [AddCommGroup W]
variable {H : AddSubgroup W} (hfin : ∀ k, 0 < k → Finite (Qt k H))
include hfin
namespace Formalism.IndefR.Fin.Four
theorem _root_.solution {g g' : W → ℂ} (h : ∀ t ∈ H, g t = g' t) : integ H g = integ H g' := by
  by_cases hg : ∃ k, 0 < k ∧ IsInv k H g
  · obtain ⟨k, hk, hgk⟩ := hg
    rw [integ_eq hfin hk hgk, integ_eq hfin hk (hgk.congr h), avg_congr k h]
  · have hg' : ¬ ∃ k, 0 < k ∧ IsInv k H g' := by
      rintro ⟨k, hk, hgk⟩
      exact hg ⟨k, hk, hgk.congr fun t ht => (h t ht).symm⟩
    rw [integ, dif_neg hg, integ, dif_neg hg']
end Formalism.IndefR.Fin.Four
