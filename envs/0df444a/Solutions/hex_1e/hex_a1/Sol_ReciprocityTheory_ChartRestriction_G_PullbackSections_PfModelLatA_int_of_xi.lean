-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.int_of_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:55:04.419337+00:00
-- url     : https://prove2.me/submissions/9c3ad1c8-9fe8-4871-9a69-1e95d8e6cd5a

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Theorems.hex_64.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_int_of_mul_Dinv
import Theorems.hex_a8.hex_21.Thm_Formalism_L2_Pj_dual_eq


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
theorem _root_.solution (hP : FactPrincipalDatum) (D : D7) {w : D.host.E}
    (hw : ∀ a ∈ D.host.AA, ∀ j ∈ D.host.AAbar, D.host.xi0 * (a * (j * w)) ∈ Dinv D) : IsIntegral ℤ w := by
  apply int_of_mul_Dinv D
  intro u hu
  rw [show Dinv D = _ from (dual_eq hP D).symm] at hu
  refine FractionalIdeal.mul_induction_on (C := fun u => w * u ∈ Dinv D) hu ?_ ?_
  · intro m hm n hn
    show w * (m * n) ∈ Dinv D
    refine FractionalIdeal.mul_induction_on (C := fun m => w * (m * n) ∈ Dinv D) hm ?_ ?_
    · intro s hs a ha
      obtain ⟨c, rfl⟩ := (mem_spanSingleton _).1 hs
      show w * (c • D.host.xi0 * a * n) ∈ Dinv D
      have h1 := hw a ha n hn
      have e : w * (c • D.host.xi0 * a * n) = c • (D.host.xi0 * (a * (n * w))) := by
        rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
        congr 1
        ring
      rw [e]
      exact mem_coe.1 (Submodule.smul_mem _ c (mem_coe.2 h1))
    · intro x y hx hy
      show w * ((x + y) * n) ∈ Dinv D
      rw [add_mul, mul_add]
      exact (Dinv D).coeToSubmodule.add_mem hx hy
  · intro x y hx hy
    show w * (x + y) ∈ Dinv D
    rw [mul_add]
    exact (Dinv D).coeToSubmodule.add_mem hx hy
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
