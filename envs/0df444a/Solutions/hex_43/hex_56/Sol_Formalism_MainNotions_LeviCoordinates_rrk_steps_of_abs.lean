-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.rrk_steps_of_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:46:09.244418+00:00
-- url     : https://prove2.me/submissions/a0ff892e-f1ae-4fae-9a95-52b0e042058b

import Definitions.hex_bf.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfL2UnfoldIdempotent
import Definitions.hex_3e.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkaMeasKabRight
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkbLeOneAddSq
import Definitions.hex_18.hex_ad.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkpCoefCont
import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
import Theorems.hex_08.hex_c6.Thm_Formalism_MainNotions_LeviCoordinates_rr_FD_of
import Theorems.hex_b7.hex_05.Thm_Formalism_MainNotions_LeviCoordinates_rr_IsReg_of
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_9f.hex_10.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_sigmaFinite
import Theorems.hex_e0.hex_29.Thm_Formalism_MainNotions_LeviCoordinates_rr_secondCountable
import Theorems.hex_2d.hex_25.Thm_Formalism_MainNotions_LeviCoordinates_rrk_idem
import Theorems.hex_44.hex_08.Thm_Formalism_MainNotions_LeviCoordinates_rrk_unfold
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hd : RegData X) (hu : UnimodA X) (hφ : PhiIdem X) (hK : AbsKernelSquareIntegrable X) :
    KernelL2RowsColumns X ∧ KerUnfold X ∧ KerIdem X := by
  obtain ⟨hH, hF, hR⟩ := hd
  have := hH
  have : SecondCountableTopology X.I.Gf := rr_secondCountable X.I X.μf
  have : (X.I.muA X.μf).IsMulLeftInvariant := rr_muA_left X.I X.μf
  have : (X.I.muA X.μf).IsMulRightInvariant := hu
  have : SigmaFinite (X.I.muA X.μf) := rr_muA_sigmaFinite X.I X.μf
  have h1 := rr_FD_of X.I X.μf X.fund hF
  have h2 := rr_IsReg_of X.I X.μf X.fund X.R hR
  have hK' : ∀ᵐ x ∂(X.I.muA X.μf).restrict X.fund,
      ∫⁻ y in X.fund, (rrk_Kab (rr_GF X.I) X.φ x y) ^ 2 ∂(X.I.muA X.μf) ≠ ∞ := hK
  refine ⟨?_, ?_, ?_⟩
  · unfold KernelL2RowsColumns CData.μ
    filter_upwards [hK'] with x hx
    exact (rrk_idem h1 hφ.1 hφ.2.1 hφ.2.2 x hx).2.2
  · intro T hT f
    exact rrk_unfold h1 hφ.1 h2 T hT.1 hT.2 hK' f
  · unfold KerIdem CData.μ
    filter_upwards [hK'] with x hx
    have := rrk_idem h1 hφ.1 hφ.2.1 hφ.2.2 x hx
    exact ⟨this.1, this.2.1⟩
end Formalism.MainNotions.LeviCoordinates
