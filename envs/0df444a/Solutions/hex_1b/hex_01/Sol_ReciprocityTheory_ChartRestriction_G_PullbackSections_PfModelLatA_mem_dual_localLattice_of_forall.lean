-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.mem_dual_localLattice_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:53:09.936431+00:00
-- url     : https://prove2.me/submissions/b7b93e68-c9ce-48b4-a43a-ce271c688157

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Theorems.hex_15.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_cc_eq_conj
import Theorems.hex_22.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_cc_cc
import Theorems.hex_a6.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_cc_mul
import Theorems.hex_8b.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_int_cc
import Theorems.hex_2e.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_herm_smul_left
import Theorems.hex_92.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_herm_smul_right
import Theorems.hex_58.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_mem_AA_of
import Theorems.hex_82.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_xi_mem_Dinv
import Theorems.hex_02.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_mem_latP
import Theorems.hex_1d.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_smul_mem_latP
import Theorems.hex_4c.hex_e5.Thm_Formalism_L2_Pj_conj_mem_AAbar
import Theorems.hex_90.hex_13.Thm_Formalism_Q3_cc_mul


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
variable (hP : FactPrincipalDatum) {D : D7} (G : Matrix (Fin r) (Fin r) D.host.E)
  (Λ : Submodule (𝓞 D.host.E) (Fin r → D.host.E))
  (hF : ∀ y, y ∈ Λ ↔ ∀ z ∈ Λ, D.host.xi0 * herm G y z ∈ Dinv D)
include hP hF
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
theorem _root_.solution {x : Fin r → D.host.E} (hx : ∀ y ∈ lattice₂ D Λ, IsIntegral ℤ (herm G x y)) : x ∈ lattice₂ D Λ := by
  refine mem_latP.2 fun a ha => ?_
  refine (hF (a • x)).2 fun z hz => ?_
  have hcc : cc (herm G x z) ∈ D.host.AA := by
    apply mem_AA_of hP D
    intro b hb
    have h1 := int_cc D (hx _ (smul_mem_latP hP hb hz))
    rwa [herm_smul_right, cc_mul, cc_cc] at h1
  have hbar : herm G x z ∈ D.host.AAbar := by
    have h2 := conj_mem_AAbar D hcc
    rwa [← cc_eq_conj, cc_cc] at h2
  rw [herm_smul_left]
  exact xi_mem_Dinv hP D ha hbar
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
