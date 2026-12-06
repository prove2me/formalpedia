-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Model.exists_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:13.98804+00:00
-- url     : https://prove2.me/submissions/e9c8e2e5-a9ce-438f-a106-a17afccfe3d4

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDataOfPositivity
import Theorems.hex_32.hex_2a.Thm_GlobalTheory_HilbertSamuel_Model_exists_data_of_positivity
import Theorems.hex_cc.hex_f6.Thm_GlobalTheory_Adelic_projSys_del_eq_one
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory
open GlobalTheory GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Model
variable {F : Type} [Field F] [NumberField F] (G : Geo F)
variable {T : ℕ} (hT : G.D + 1 ≤ T) (β J : ℝ) (hβ : 1 ≤ β)
omit G
namespace GlobalTheory.HilbertSamuel.Model
theorem _root_.solution {M : ℕ} (hM : 1 ≤ M) {T : ℕ} (hT : M + 1 ≤ T) :
    ∃ X : Data F, X.D = M ∧ X.T = T ∧ 0 < X.d ∧ X.del = 1 ∧ X.Positivity ∧ X.MulStable ∧
      X.MulBound (fun _ => X.beta) ∧ X.ShortGenerators ∧ X.ShortFamily X.D X.LamD ∧ X.ShortFamily X.T X.LamT := by
  obtain ⟨X, h₁, h₂, h₃, h₄, h⟩ := exists_data_of_positivity (Proj.geo F hM) (T := T) hT (Proj.positivity F hM)
  exact ⟨X, h₁, h₂, (Proj.finrank_global_pos F hM T).trans_eq h₃.symm, h₄.trans (projSys.del_eq_one F M), h⟩
end GlobalTheory.HilbertSamuel.Model
