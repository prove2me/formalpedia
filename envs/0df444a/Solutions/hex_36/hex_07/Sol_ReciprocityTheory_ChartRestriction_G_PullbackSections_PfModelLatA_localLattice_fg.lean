-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.localLattice_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:16:51.32793+00:00
-- url     : https://prove2.me/submissions/de62b287-5b1f-4efb-8001-7936a9cc062c

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Theorems.hex_02.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_mem_latP
import Theorems.hex_b2.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_normCc_mem_AA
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
theorem _root_.solution (D : D7) (Λ : Submodule (𝓞 D.host.E) (Fin r → D.host.E)) (hΛ : Λ.FG) : (lattice₂ D Λ).FG := by
  set N : ℕ := Ideal.absNorm D.host.ccK
  have hN : (N : D.host.E) ≠ 0 := by
    have : N ≠ 0 := fun h => D.host.ccK_ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast this
  let f : (Fin r → D.host.E) →ₗ[𝓞 D.host.E] (Fin r → D.host.E) := (N : 𝓞 D.host.E) • LinearMap.id
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 : (N : D.host.E) • x = (N : D.host.E) • y := by
      have e : ∀ z : Fin r → D.host.E, f z = (N : D.host.E) • z := fun z => by
        show (N : 𝓞 D.host.E) • z = _
        rw [← algebraMap_smul D.host.E (N : 𝓞 D.host.E) z, map_natCast]
      rw [← e, ← e]; exact hxy
    exact smul_right_injective _ hN h1
  apply Submodule.fg_of_fg_map_injective f hf
  have hI := isNoetherian_of_fg_of_noetherian Λ hΛ
  refine isNoetherian_submodule.1 hI _ ?_
  rintro _ ⟨v, hv, rfl⟩
  show (N : 𝓞 D.host.E) • v ∈ Λ
  rw [← algebraMap_smul D.host.E (N : 𝓞 D.host.E) v, map_natCast]
  exact mem_latP.1 hv _ (normCc_mem_AA D)
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
