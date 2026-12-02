-- Prove2me | solution 1 for Formalism.ExponentWindows.G.PT.coeffs_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:26.479215+00:00
-- url     : https://prove2.me/submissions/788f5c61-d5c1-4375-ac21-d4765eb7f72b

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_35.hex_5d.Thm_Formalism_ExponentWindows_G_PT_exists_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.PT
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.PT
theorem _root_.solution {r : ℕ} (lam : Fin r → D) (h : LinearIndependent LL lam) (x : Fin r → Ks)
    (h0 : ∑ k, x k • ((1 : Ks) ⊗ₜ[LL] lam k) = 0) (k : Fin r) : x k = 0 := by
  obtain ⟨f, hf⟩ := exists_dual lam h k
  have h1 := congrArg ((TensorProduct.rid LL Ks).toLinearMap ∘ₗ LinearMap.lTensor Ks f) h0
  rw [map_sum, map_zero] at h1
  rw [Finset.sum_eq_single k] at h1
  · simpa [TensorProduct.smul_tmul', hf] using h1
  · intro j _ hj
    simp [TensorProduct.smul_tmul', hf, hj]
  · intro hk
    exact absurd (Finset.mem_univ k) hk
end Formalism.ExponentWindows.G.PT
