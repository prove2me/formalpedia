-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:39:14.797302+00:00
-- url     : https://prove2.me/submissions/b583d861-2aa2-46e9-84f3-e99b7a31f12d

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_c7.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n']
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (TT : Finset (Fin n')) (y q : ℤ) (z : ℕ) (hy : y = (n' : ℤ) * q + z) (hz : z < n') :
    posOf n' y ∈ TT ↔ z ∈ TT.map Fin.valEmbedding := by
  have hv : (posOf n' y).val = z := by
    have h1 := posOf_val n' y
    rw [hy, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hz)] at h1
    rw [hy, add_comm]
    exact_mod_cast h1
  constructor
  · intro h
    exact mem_map.2 ⟨posOf n' y, h, hv⟩
  · intro h
    obtain ⟨a, ha, hav⟩ := mem_map.1 h
    have : a = posOf n' y := Fin.ext (by rw [hv]; exact hav)
    rw [← this]; exact ha
end Formalism.MainNotions.G.WittFrameLocaliserOrders
