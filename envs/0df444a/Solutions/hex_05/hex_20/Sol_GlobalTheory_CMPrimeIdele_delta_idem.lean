-- Prove2me | solution 1 for GlobalTheory.CMPrimeIdele.delta_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:55:50.26699+00:00
-- url     : https://prove2.me/submissions/59ee0ea7-74e1-459b-8b03-704cceb32dca

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Theorems.hex_10.hex_e7.Thm_GlobalTheory_CMPrimeIdele_ev_mul
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_CMPrimeIdele_delta_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.CMPrimeIdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}
variable {Φ : AE F E →+* FiniteAdeleRing (𝓞 E) E}
variable (hΦ : Comp Φ)
include hΦ
namespace GlobalTheory.CMPrimeIdele
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {e : AE F E} (h : IsDelta Φ P e) : e * e = e := by
  refine delta_unique hΦ ⟨by rw [map_mul, h.1, zero_mul], by rw [ev_mul, h.2.1, one_mul], fun Q hQ => ?_⟩ h
  rw [ev_mul, h.2.2 Q hQ, zero_mul]
end GlobalTheory.CMPrimeIdele
