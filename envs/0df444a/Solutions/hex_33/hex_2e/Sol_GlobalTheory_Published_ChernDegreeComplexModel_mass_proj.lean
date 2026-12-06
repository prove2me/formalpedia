-- Prove2me | solution 1 for GlobalTheory.Published.ChernDegreeComplexModel.mass_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:40:35.906731+00:00
-- url     : https://prove2.me/submissions/a881f382-b946-4674-a656-945217d6f311

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_52.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernDegreePoint_f11e9be2d82b1ae3
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Theorems.hex_27.hex_30.Thm_GlobalTheory_Published_ChernDegreeComplexModel_hyp_proj
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_8c.hex_e3.Thm_GlobalTheory_ProjVar_proj_dim
import Theorems.hex_07.hex_ea.Thm_GlobalTheory_Published_ArDegreeModel_hyp_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ChernDegreeComplexModel
variable (Y : Var ℂ)
namespace GlobalTheory.Published.ChernDegreeComplexModel
theorem _root_.solution (H : ChernDegreeComplex) (n : ℕ) :
    (fs (proj ℂ n) (RingHom.id ℂ)).chernInt n Set.univ (fun _ => 1) = 1 := by
  obtain ⟨r, hr, hfs, hint⟩ := hyp_proj n
  have key := (H (proj ℂ n) (projHyp ℂ n) (proj ℂ n).O1 r hr _ hfs).2
  rw [hint, proj_dim] at key
  exact_mod_cast key
end GlobalTheory.Published.ChernDegreeComplexModel
