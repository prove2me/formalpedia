-- Prove2me | solution 1 for GlobalTheory.EtaValues.intValuation_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:53:36.967719+00:00
-- url     : https://prove2.me/submissions/49904741-9e84-41ec-a687-4bc8e3859e87

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_2e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInv
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
import Definitions.hex_35.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HvMemOfInert

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.EtaValues
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.EtaValues
theorem _root_.solution {a : 𝓞 L} (ha : a ≠ 0) (v : HeightOneSpectrum (𝓞 L)) :
    v.intValuation a = WithZero.exp (-(cnt a v : ℤ)) := by
  rw [HeightOneSpectrum.intValuation_if_neg _ ha]
  rfl
end GlobalTheory.EtaValues
