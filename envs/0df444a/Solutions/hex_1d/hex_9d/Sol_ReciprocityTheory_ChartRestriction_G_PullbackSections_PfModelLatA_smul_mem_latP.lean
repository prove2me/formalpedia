-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.smul_mem_latP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:29:56.119802+00:00
-- url     : https://prove2.me/submissions/a16b938a-a4a5-4419-b3eb-90fbf2bf9e92

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Theorems.hex_bc.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_int_of_AA_mul
import Theorems.hex_02.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_mem_latP
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
open NumberField Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD FractionalIdeal
variable {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
theorem _root_.solution (hP : FactPrincipalDatum) {D : D7} {Λ : Submodule (𝓞 D.host.E) (Fin r → D.host.E)}
    {b : D.host.E} (hb : b ∈ D.host.AA⁻¹) {z : Fin r → D.host.E} (hz : z ∈ Λ) : b • z ∈ lattice₂ D Λ := by
  refine mem_latP.2 fun a ha => ?_
  obtain ⟨c, hc⟩ := int_of_AA_mul hP D ha hb
  rw [smul_smul, ← hc, algebraMap_smul]
  exact Λ.smul_mem c hz
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
