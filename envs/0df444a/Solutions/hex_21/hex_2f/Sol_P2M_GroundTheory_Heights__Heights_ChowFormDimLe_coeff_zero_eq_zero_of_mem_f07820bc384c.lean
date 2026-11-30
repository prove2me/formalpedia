-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowFormDimLe_coeff_zero_eq_zero_of_mem_f07820bc384c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T04:09:58.138293+00:00
-- url     : https://prove2.me/submissions/68b90459-e1ea-4c66-aa5f-a20b9ad1152f

import Mathlib
import Definitions.hex_99.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowFormDim
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_2a.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChowFormDimLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.ChowFormDimLe
namespace GroundTheory.Heights₂.Heights.ChowFormDimLe
theorem _root_.solution {F : Type} [Field F] {n : ℕ} {I : Ideal (MvPolynomial (Fin n) F)}
    (hI : IsProjPrime I) {g : MvPolynomial (Fin n) F} (hg : g ∈ I) : coeff 0 g = 0 := by
  by_contra h
  have h0 := hI.isHomog g hg 0
  rw [homogeneousComponent_zero] at h0
  exact hI.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h0 ((Ne.isUnit h).map C))
end GroundTheory.Heights₂.Heights.ChowFormDimLe
