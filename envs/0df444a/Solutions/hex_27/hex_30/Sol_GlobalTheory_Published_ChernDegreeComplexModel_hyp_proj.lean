-- Prove2me | solution 1 for GlobalTheory.Published.ChernDegreeComplexModel.hyp_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:48:36.357485+00:00
-- url     : https://prove2.me/submissions/aa006cd4-eb15-47aa-9d40-b4bc380cae3e

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_52.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernDegreePoint_f11e9be2d82b1ae3
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_69.hex_0b.Thm_GlobalTheory_Published_ArDegreeModel_isCInf_fs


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
theorem _root_.solution (n : ℕ) : ∃ r, Presents (projHyp ℂ n) (proj ℂ n).O1 r ∧
    (fs (proj ℂ n) (RingHom.id ℂ)).IsCInf ∧ (proj ℂ n).inter (fun _ => projHyp ℂ n) = 1 :=
  ⟨_, (proj ℂ n).presents_hyp (proj_gen_mem ℂ n 0), isCInf_fs (proj ℂ n) (RingHom.id ℂ), inter_projHyp ℂ n⟩
end GlobalTheory.Published.ChernDegreeComplexModel
