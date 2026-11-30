-- Prove2me | solution 1 for Formalism.L2.Pj.eq_zero_of_ord_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:08:07.388769+00:00
-- url     : https://prove2.me/submissions/c642daff-1ef4-4f43-b0e4-710591537114

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_be.hex_eb.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_eq
import Theorems.hex_82.hex_67.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_vL_eq_top_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.Gaps.EtaleWeightGaps
namespace Formalism.L2.Pj
theorem _root_.solution {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {A : Type*} [CommRing A] [Algebra O A] {ϖ : O} [∀ ζ : Pts O A, IsDVRAt ζ] (h : IsUnif A ϖ) (c : A)
    (hc : ∀ ζ : Pts O A, ord ϖ ζ c = ⊤) : c = 0 := by
  obtain ⟨n, hn⟩ := h.denom c
  have hb : (⟨ϖ ^ n • c, hn⟩ : ↥(As O A)) = 0 := by
    apply eq_zero_of_localization
    intro J hJ
    let ζ : Pts O A := ⟨J, hJ⟩
    have h1 := hc ζ
    rw [ord_eq ζ h hn, ordAt] at h1
    have h2 : vL ζ ⟨ϖ ^ n • c, hn⟩ = ⊤ := by
      by_contra hne
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
      rw [← hk, ENat.map_natCast, ← WithTop.coe_add] at h1
      exact WithTop.coe_ne_top h1
    exact (vL_eq_top_iff ζ _).1 h2
  have h3 : ϖ ^ n • c = 0 := congrArg Subtype.val hb
  rw [Algebra.smul_def, map_pow] at h3
  exact (h.isUnit.pow n).mul_right_eq_zero.1 h3
end Formalism.L2.Pj
