-- Prove2me | solution 2 for PI.AdCpctDenWork.mem_intAd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:34.934392+00:00
-- url     : https://prove2.me/submissions/47cf153b-3321-449b-a072-04a578ad6544

import Mathlib
import Definitions.hex_0c.hex_27.Def_Formalism_PeriodIntegrals_AdCpctDen
import Definitions.hex_9e.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicCompactDensity_ExistsNatLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AdCpctDenWork
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable {F : Type} [Field F] [NumberField F]
theorem solution (a : FiniteAdeleRing (𝓞 F) F) :
    a ∈ intAd F ↔ ∀ v : HeightOneSpectrum (𝓞 F), a v ∈ v.adicCompletionIntegers F := by 
  exact Iff.rfl
