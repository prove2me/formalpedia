-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.twist_slice_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T10:48:38.592489+00:00
-- url     : https://prove2.me/submissions/271d1a4c-a563-416b-9950-2b80c6eded13

import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff
import Theorems.hex_b0.hex_ce.Thm_Formalism_MainNotions_Proposition5Numerics_offT_eq_zero
import Theorems.hex_f8.hex_de.Thm_Formalism_MainNotions_Proposition5Numerics_multideg_onT
import Theorems.hex_dc.hex_ed.Thm_Formalism_MainNotions_Proposition5Numerics_slice_support
import Theorems.hex_8c.hex_3b.Thm_Formalism_MainNotions_Proposition5Numerics_twistSub_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (T : Set ι) (F : MvPolynomial (ι × Fin n) R)
variable (LL : Letters ι) (S : Set ι) (j : Fin n)
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (M m : ι × Fin n →₀ ℕ) (hm : m ∈ (twistSub LL S j (sliceT T F M)).support) :
    offT T m = 0 := by
  obtain ⟨u, hu, hmu⟩ := twistSub_support LL S j _ m hm
  obtain ⟨mo, _, _, rfl⟩ := slice_support T F M u hu
  exact offT_eq_zero T m fun i hi => (hmu i).trans (multideg_onT T mo i hi)
end Formalism.MainNotions.Proposition5Numerics
