-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.exists_residue_field_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:53:49.607146+00:00
-- url     : https://prove2.me/submissions/5883b8ae-389d-42dc-8dd2-311c5c20d69b

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_f9.hex_7c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_witt_vector_constant_zero_dvd_p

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {p f : ℕ} [Fact p.Prime] {L : Type} [CommRing L] (φ : WF p f →+* L) (hφ : φ (p : WF p f) = 0) :
    ∃ ι : GaloisField p f →+* L, ∀ x, ι (WittVector.constantCoeff x) = φ x := by
  have hk : RingHom.ker (WittVector.constantCoeff : WF p f →+* GaloisField p f) ≤ RingHom.ker φ := by
    intro x hx
    obtain ⟨y, rfl⟩ := witt_vector_constant_zero_dvd_p x hx
    rw [RingHom.mem_ker, map_mul, hφ, zero_mul]
  refine ⟨(WittVector.constantCoeff : WF p f →+* GaloisField p f).liftOfRightInverse (WittVector.teichmuller p)
    (fun x => WittVector.teichmuller_coeff_zero p x) ⟨φ, hk⟩, fun x => ?_⟩
  exact RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨φ, hk⟩ x
end Formalism.MainNotions.G.WittFrameLocaliserOrders
