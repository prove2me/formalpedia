-- Prove2me | solution 1 for NRR.AAK.simplestRoute_maximalFlagEncoding_complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:56:06.945439+00:00
-- url     : https://prove2.me/submissions/57233af3-c9b7-4e82-a18f-a77e8ace3f3b

import Definitions.hex_66.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepOne
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Theorems.hex_f8.hex_57.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_everyMaximalFlagEncoded

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.AAK
namespace NRR.AAK
theorem _root_.solution :
    ∀ {p : Nat} (hp : Nat.Prime p),
      FoxNeuwirthOrderComplex.MaximalFlagCode.EveryMaximalFlagEncoded hp :=
  fun hp => FoxNeuwirthOrderComplex.MaximalFlagCode.everyMaximalFlagEncoded hp
end NRR.AAK
