-- Prove2me | solution 2 for GlobalTheory.Mem.Chr.mem_UOT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:56:30.751333+00:00
-- url     : https://prove2.me/submissions/436a0f6b-1ce8-42de-80f6-0dfe954664cf

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
theorem solution {x : DtT H} : x ∈ UOT H ↔ ∃ a : Ideles H.E,
    (∀ v, Valued.v ((a : AdeleRing (𝓞 H.E) H.E).2 v) = 1) ∧ QuotientGroup.mk a = x := by 
  exact Iff.rfl
