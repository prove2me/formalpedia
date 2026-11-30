-- Prove2me | solution 1 for PoleLengthBounds.eq_zero_of_ord_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:50:32.986056+00:00
-- url     : https://prove2.me/submissions/155291f7-bc97-41eb-a07c-56190945cb89

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_9f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_EqZeroOfOrdTop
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
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {A : Type*} [CommRing A] [Algebra O A] {ϖ : O}
namespace PoleLengthBounds
theorem _root_.solution [∀ ζ : Pts O A, IsDVRAt ζ] (h : IsUnif A ϖ) {x : A} (hx : ∀ ζ : Pts O A, ord ϖ ζ x = ⊤) : x = 0 := by
  obtain ⟨n, hn⟩ := h.denom x
  have h0 : (⟨ϖ ^ n • x, hn⟩ : ↥(As O A)) = 0 := by
    refine eq_zero_of_localization _ fun J hJ => ?_
    have h1 := hx ⟨J, hJ⟩
    rw [ord_eq _ h hn, ordAt, WithTop.add_eq_top] at h1
    rcases h1 with h1 | h1
    · rw [ENat.map_eq_top_iff] at h1
      exact (vL_eq_top_iff (ζ := (⟨J, hJ⟩ : Pts O A)) _).1 h1
    · exact absurd h1 (WithTop.coe_ne_top)
  have h2 : ϖ ^ n • x = 0 := congrArg Subtype.val h0
  rw [Algebra.smul_def, map_pow] at h2
  exact ((h.isUnit.pow n).mul_right_eq_zero).1 h2
end PoleLengthBounds
