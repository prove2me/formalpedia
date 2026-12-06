-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Model.exists_data_of_positivity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:17.796744+00:00
-- url     : https://prove2.me/submissions/0203cc26-6004-4df9-91cd-d4782cabcb0e

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDataOfPositivity
import Theorems.hex_17.hex_a2.Thm_GlobalTheory_HermTools_IsFull_latRank_eq
import Theorems.hex_3f.hex_e9.Thm_GlobalTheory_HilbertSamuel_Model_exists_mulBound
import Theorems.hex_d4.hex_73.Thm_GlobalTheory_HilbertSamuel_Model_exists_regen
import Theorems.hex_46.hex_6f.Thm_GlobalTheory_HilbertSamuel_Model_mulStable
import Theorems.hex_f2.hex_01.Thm_GlobalTheory_HilbertSamuel_Model_positivity_regen
import Theorems.hex_97.hex_4a.Thm_GlobalTheory_HilbertSamuel_Model_shortFamily
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open scoped ENNReal
namespace GlobalTheory.HilbertSamuel
open GlobalTheory.Adelic
namespace Data
variable {F : Type} [Field F] [NumberField F] (X : Data F)
end Data
end GlobalTheory.HilbertSamuel
end
end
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
include hT
theorem solution (h : G.Positivity) :
    ∃ X : Data F, X.D = G.D ∧ X.T = T ∧ X.d = Module.finrank F (G.global T) ∧ X.del = G.del ∧ X.Positivity ∧
      X.MulStable ∧ X.MulBound (fun _ => X.beta) ∧ X.ShortGenerators ∧ X.ShortFamily X.D X.LamD ∧
      X.ShortFamily X.T X.LamT := by
  obtain ⟨n, w, hw, Λ, hs, -⟩ := exists_regen G
  obtain ⟨β, hβ⟩ := exists_mulBound (regen G w hw Λ) (T := T) hT
  have h1 := le_max_right β 1
  exact ⟨data (regen G w hw Λ) T hT (max β 1) 0 h1, rfl, rfl, Data.d_eq_finrank _, rfl,
    positivity_regen G h w hw Λ, mulStable (regen G w hw Λ) hT _ 0 h1, hβ _ (le_max_left _ _) h1 0, hs,
    shortFamily (regen G w hw Λ) hT _ 0 h1 _, shortFamily (regen G w hw Λ) hT _ 0 h1 _⟩
