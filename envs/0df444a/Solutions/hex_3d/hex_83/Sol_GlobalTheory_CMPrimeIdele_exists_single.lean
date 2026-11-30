-- Prove2me | solution 1 for GlobalTheory.CMPrimeIdele.exists_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:36:07.25272+00:00
-- url     : https://prove2.me/submissions/2e0be93b-5b1b-40e6-bfc4-28a14f1b909f

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp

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
namespace GlobalTheory.CMPrimeIdele
theorem _root_.solution (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    ∃ α : FiniteAdeleRing (𝓞 K) K, α v = 1 ∧ ∀ w, w ≠ v → α w = 0 :=
  ⟨Formalism.UG.P.afsplitF v 1, Formalism.UG.P.afsplitF_self v 1, fun w hw => Formalism.UG.P.afsplitF_ne v w hw 1⟩
end GlobalTheory.CMPrimeIdele
