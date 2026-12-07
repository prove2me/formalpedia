-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.mem_latP
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:48:54.11674+00:00
-- url     : https://prove2.me/submissions/ecea97da-dde1-4503-8dad-f3a0e2ab0c29

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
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
theorem solution {D : D7} {Λ : Submodule (𝓞 D.host.E) (Fin r → D.host.E)} {v : Fin r → D.host.E} :
    v ∈ lattice₂ D Λ ↔ ∀ a ∈ D.host.AA, a • v ∈ Λ := by 
  exact Iff.rfl
