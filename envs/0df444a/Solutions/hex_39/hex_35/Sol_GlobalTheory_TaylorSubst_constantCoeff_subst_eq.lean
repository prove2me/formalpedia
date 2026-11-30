-- Prove2me | solution 1 for GlobalTheory.TaylorSubst.constantCoeff_subst_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:11.102183+00:00
-- url     : https://prove2.me/submissions/8a47bca3-daee-4ce7-9009-fa411597ee1d

import Mathlib
import Definitions.hex_c8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrder
import Theorems.hex_4a.hex_03.Thm_GlobalTheory_TaylorSubst_subst_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.TaylorSubst
variable {k : Type} [Field k]
namespace GlobalTheory.TaylorSubst
theorem _root_.solution (χ u : PowerSeries k) (hu : PowerSeries.constantCoeff u = 0) :
    PowerSeries.constantCoeff (χ.subst u : PowerSeries k) = PowerSeries.constantCoeff χ := by
  rw [subst_decomp χ u hu]
  simp [hu]
end GlobalTheory.TaylorSubst
