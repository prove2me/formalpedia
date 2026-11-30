-- Prove2me | solution 1 for GlobalTheory.CMPrimeIdele.delta_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:38:02.888865+00:00
-- url     : https://prove2.me/submissions/2237a77b-1d93-4599-9845-bb018138ed6a

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Theorems.hex_57.hex_45.Thm_P2M_GlobalTheory_CMPrimeIdele_Comp_ext__3b99daa443cc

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
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {e e' : AE F E} (h : IsDelta Φ P e)
    (h' : IsDelta Φ P e') : e = e' := by
  refine hΦ.ext' (h.1.trans h'.1.symm) fun Q => ?_
  by_cases hQ : Q = P
  · rw [hQ, h.2.1, h'.2.1]
  · rw [h.2.2 Q hQ, h'.2.2 Q hQ]
end GlobalTheory.CMPrimeIdele
