-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.digit_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:43:16.969461+00:00
-- url     : https://prove2.me/submissions/491de5dc-365f-45a8-9136-eee0af2a34f1

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Theorems.hex_f7.hex_88.Thm_Formalism_MainNotions_PlaneGram_Br_gO_inj
import Theorems.hex_4e.hex_e1.Thm_Formalism_MainNotions_PlaneGram_Br_inClass_iff
import Theorems.hex_6d.hex_da.Thm_Formalism_MainNotions_PlaneGram_Br_lift_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)
namespace Formalism.MainNotions.PlaneGram.Br
theorem _root_.solution (ρ : (toData Dt).Tau → Fin r → ℕ) (F : MvPolynomial (PlaneGramData.TL J Dt.nL r × Fin r) (G.KK O)) :
    (toData Dt).digitPart p ρ (rename (Prod.map (gO Dt) id) F) =
      rename (Prod.map (fM Dt) id) (Dt.Fdig (fun x => ρ ((zE J).symm x.1.1, x.1.2) x.2) F) := by
  classical
  unfold TwistData.digitPart PlaneGramData.SignedChainData.Fdig
  rw [support_rename_of_injective (gO_inj Dt),
    Finset.sum_image (fun a _ b _ h => Finsupp.mapDomain_injective (gO_inj Dt) h), map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun mo _ => ?_
  rw [coeff_rename_mapDomain _ (gO_inj Dt)]
  by_cases hd : Dt.digOK (fun x => ρ ((zE J).symm x.1.1, x.1.2) x.2) mo
  · rw [if_pos ((inClass_iff Dt ρ mo).2 hd), if_pos hd, map_mul, rename_C, lift_mono,
      C_mul_monomial, mul_one]
  · rw [if_neg (fun h => hd ((inClass_iff Dt ρ mo).1 h)), if_neg hd]
end Formalism.MainNotions.PlaneGram.Br
