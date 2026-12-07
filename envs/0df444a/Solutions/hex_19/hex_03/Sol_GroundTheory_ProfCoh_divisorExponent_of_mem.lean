-- Prove2me | solution 1 for GroundTheory.ProfCoh.divisorExponent_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:54:10.766429+00:00
-- url     : https://prove2.me/submissions/9c397e54-1ee7-4df5-a90d-d63f35dc7a49

import Mathlib
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Definitions.hex_29.hex_cc.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSPresentation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
omit [NumberField K]
namespace GroundTheory.ProfCoh
theorem _root_.solution (D : sDivisor S) {v : HeightOneSpectrum (𝓞 K)} (h : v ∈ S) :
    divisorExponent D v = 0 :=
  dif_pos h
end GroundTheory.ProfCoh
