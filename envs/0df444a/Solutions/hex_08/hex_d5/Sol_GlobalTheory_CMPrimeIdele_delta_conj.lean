-- Prove2me | solution 1 for GlobalTheory.CMPrimeIdele.delta_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:57:29.995922+00:00
-- url     : https://prove2.me/submissions/a3119f7b-f0d3-47ed-813b-c308c6605e14

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Theorems.hex_ed.hex_ff.Thm_GlobalTheory_CMPrimeIdele_parts_cA
import Theorems.hex_68.hex_c2.Thm_P2M_GlobalTheory_CMPrimeIdele_Comparison__conj_82669e03c325
import Theorems.hex_05.hex_20.Thm_GlobalTheory_CMPrimeIdele_delta_idem
import Theorems.hex_76.hex_0d.Thm_GlobalTheory_CMPrimeIdele_tie_iff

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
theorem _root_.solution (hσ : IsCMExt F E σ) {P : HeightOneSpectrum (𝓞 E)} {e : AE F E} (h : IsDelta Φ P e) :
    IsDelta Φ (cP hσ P) (cA σ e) := by
  have he := delta_idem hΦ h
  refine (tie_iff hΦ (by rw [← map_mul, he]) (by rw [(parts_cA e).1, h.1, map_zero]) _).1 ?_
  exact ((tie_iff hΦ he h.1 P).2 h).conj hσ
end GlobalTheory.CMPrimeIdele
