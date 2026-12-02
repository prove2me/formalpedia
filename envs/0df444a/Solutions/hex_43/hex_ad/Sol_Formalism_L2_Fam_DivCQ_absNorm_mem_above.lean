-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.absNorm_mem_above
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:05:31.235023+00:00
-- url     : https://prove2.me/submissions/3795dca4-6d44-4055-a3fa-3fb881fb2523

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.Fam.DivCQ
theorem _root_.solution (v : HeightOneSpectrum (𝓞 D.host.F)) (w : HeightOneSpectrum (𝓞 D.host.E))
    (hw : w ∈ aboveF (L := D.host.E) D.host.F v) : OverP D.host (Ideal.absNorm v.asIdeal) w := by
  have hw' : w ∈ {P : HeightOneSpectrum (𝓞 D.host.E) | P.under (𝓞 D.host.F) = v} :=
    (Set.Finite.mem_toFinset (finite_aboveF _ v)).1 hw
  replace hw' : w.under (𝓞 D.host.F) = v := hw'
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 D.host.F) ∈ (w.under (𝓞 D.host.F)).asIdeal := by
    rw [hw']; exact Ideal.absNorm_mem _
  have h1 := Ideal.mem_comap.1 h0
  rw [map_natCast] at h1
  exact h1
end Formalism.L2.Fam.DivCQ
