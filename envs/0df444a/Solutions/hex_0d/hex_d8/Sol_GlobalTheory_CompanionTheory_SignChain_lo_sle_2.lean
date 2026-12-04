-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SignChain.lo_sle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:15:42.760146+00:00
-- url     : https://prove2.me/submissions/07172898-523f-42a5-9b55-437d93972fa5

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
import Theorems.hex_26.hex_b8.Thm_GlobalTheory_CompanionTheory_SignChain_eq_of_rk_le
import Theorems.hex_ef.hex_15.Thm_GlobalTheory_CompanionTheory_SignChain_sle_refl
import Theorems.hex_f2.hex_30.Thm_GlobalTheory_CompanionTheory_SignChain_lo_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}
namespace GlobalTheory.CompanionTheory.SignChain
theorem _root_.solution {S : Finset (Fin m → SignType)} (h : S.Nonempty)
    (hc : IsChain SLe (↑S : Set (Fin m → SignType))) {x} (hx : x ∈ S) : SLe (lo S) x := by
  have hmin : rk (lo S) ≤ rk x := by
    rw [lo, dif_pos h]; exact (S.exists_min_image rk h).choose_spec.2 x hx
  by_cases hne : lo S = x
  · rw [hne]; exact sle_refl x
  · rcases hc (Finset.mem_coe.mpr (lo_mem h)) (Finset.mem_coe.mpr hx) hne with h' | h'
    · exact h'
    · rw [eq_of_rk_le h' hmin]; exact sle_refl _
end GlobalTheory.CompanionTheory.SignChain
