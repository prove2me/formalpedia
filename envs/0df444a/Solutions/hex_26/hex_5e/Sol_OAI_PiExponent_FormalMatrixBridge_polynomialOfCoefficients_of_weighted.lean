-- Prove2me | solution 1 for OAI.PiExponent.FormalMatrixBridge.polynomialOfCoefficients_of_weighted
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:33:07.265944+00:00
-- url     : https://prove2.me/submissions/6d2ab14c-fd28-4e18-b885-ed9e1f2a8f11

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Theorems.hex_00.hex_30.Thm_OAI_PiExponent_polynomialOfCoefficients_coeff
import Theorems.hex_84.hex_11.Thm_OAI_PiExponent_polynomialOfCoefficients_support
namespace OAI

noncomputable section

namespace PiExponent.FormalMatrixBridge

theorem _root_.PiBaseBProof.OAI_PiExponent_FormalMatrixBridge_polynomialOfCoefficients_of_weighted {m : ℕ}
    (W : Fin (m + 1) → ℝ) (hW : ∀ i, 0 < W i) (H : ℝ)
    (p : PiExponentApprox.FramePolynomial m)
    (hp : PiExponentApprox.HasWeightedDegreeLE W H p) :
    polynomialOfCoefficients (realWeightedSimplex W H)
      (fun a => p.coeff (InterpolationMatrix.exponentVector a.val)) = p := by
  classical
  ext d
  by_cases hd : (fun i => d i) ∈ realWeightedSimplex W H
  · have he := polynomialOfCoefficients_coeff (realWeightedSimplex W H)
      (fun a => p.coeff (InterpolationMatrix.exponentVector a.val))
      ⟨fun i => d i, hd⟩
    simpa only [exponentVector_coe] using he
  · have hpzero : p.coeff d = 0 := by
      by_contra hne
      apply hd
      apply (mem_realWeightedSimplex hW).mpr
      simpa only [PiExponentApprox.monomialWeight, mul_comm] using
        hp d (MvPolynomial.mem_support_iff.mpr hne)
    rw [hpzero]
    by_contra hne
    have hmem := MvPolynomial.mem_support_iff.mpr hne
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp
      (polynomialOfCoefficients_support _ _ hmem)
    apply hd
    have hea : a = fun i => d i := by
      funext i
      simpa only [InterpolationMatrix.exponentVector_apply] using
        congrArg (fun e : Fin (m + 1) →₀ ℕ => e i) he
    simpa only [← hea] using ha

end PiExponent.FormalMatrixBridge

end

end OAI

theorem solution : type_of% @PiBaseBProof.OAI_PiExponent_FormalMatrixBridge_polynomialOfCoefficients_of_weighted := @PiBaseBProof.OAI_PiExponent_FormalMatrixBridge_polynomialOfCoefficients_of_weighted
