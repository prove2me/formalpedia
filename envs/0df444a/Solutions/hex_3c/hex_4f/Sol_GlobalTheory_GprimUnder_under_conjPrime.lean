-- Prove2me | solution 1 for GlobalTheory.GprimUnder.under_conjPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:25:49.886598+00:00
-- url     : https://prove2.me/submissions/d55c88dc-c6c3-4c54-b6af-c542c42109b2

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_01.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTypePrimeUnderEq
import Theorems.hex_bf.hex_ae.Thm_GlobalTheory_GprimUnder_conjO_algebraMap
import Theorems.hex_ec.hex_5c.Thm_GlobalTheory_GprimUnder_mem_conjPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.GprimUnder
namespace GlobalTheory.GprimUnder
theorem _root_.solution (X : Fields) (hX : X.Ok) (P : HeightOneSpectrum (𝓞 X.E)) :
    (conjPrime X P).under (𝓞 X.F) = P.under (𝓞 X.F) := by
  apply HeightOneSpectrum.ext
  ext x
  show algebraMap (𝓞 X.F) (𝓞 X.E) x ∈ (conjPrime X P).asIdeal ↔ algebraMap (𝓞 X.F) (𝓞 X.E) x ∈ P.asIdeal
  rw [mem_conjPrime, conjO_algebraMap X hX]
end GlobalTheory.GprimUnder
