-- Prove2me | solution 1 for Formalism.ExponentWindows.exists_div_of_isDistinguishedAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:12:14.124793+00:00
-- url     : https://prove2.me/submissions/9b9c9338-736b-4f88-9c7e-3d8bca08fc22

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Theorems.hex_f3.hex_0a.Thm_Formalism_ExponentWindows_order_map_toNat_of_isDistinguishedAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {I : Ideal O} [IsAdicComplete I O] (hI : I ≠ ⊤)
    {E : Polynomial O} (hE : E.IsDistinguishedAt I) (F : PowerSeries O) :
    ∃ (q : PowerSeries O) (r : Polynomial O), r.degree < E.natDegree ∧
      F = (E : PowerSeries O) * q + r := by
  have H := hE.isWeierstrassDivisorAt hI
  have hd := H.isWeierstrassDivisionAt_div_mod F
  refine ⟨H.div F, H.mod F, ?_, hd.eq_mul_add⟩
  have h1 := hd.degree_lt
  rwa [order_map_toNat_of_isDistinguishedAt hI hE] at h1
end Formalism.ExponentWindows
