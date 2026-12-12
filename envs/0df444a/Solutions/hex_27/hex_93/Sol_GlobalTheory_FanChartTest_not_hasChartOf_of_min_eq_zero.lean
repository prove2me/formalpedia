-- Prove2me | solution 1 for GlobalTheory.FanChartTest.not_hasChartOf_of_min_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:25:34.459482+00:00
-- url     : https://prove2.me/submissions/91c02157-d8fa-4099-9afa-162c19c80d18

import Mathlib
import Definitions.hex_b6.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ToroidalChartsForFan_6a43ab9cb065e27d
import Definitions.hex_8e.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotHasChartOfOfMinEqZero_4b41a1b18fd2a94e
import Theorems.hex_f0.hex_3e.Thm_GlobalTheory_FanChartTest_projective_of_free_int
import Theorems.hex_fe.hex_f6.Thm_GlobalTheory_FanChartTest_pos_of_mem
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_fe.hex_17.Thm_GlobalTheory_IsSymplecticFamily_linearIndependent
import Theorems.hex_b7.hex_7f.Thm_GlobalTheory_PolFan_IsCone_linearIndependent
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_48.hex_a7.Thm_GlobalTheory_Toroidal_IsPartOfBasis_linearIndependent
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.MumfordChart
open GlobalTheory GlobalTheory.FanChartTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {φ : InvFun (𝓞 E)} {Z : Model Xo c β} {BD : EffCartierData Z.X} {d : ℕ} {x : gen Z}
namespace GlobalTheory.FanChartTest
theorem _root_.solution (h0 : min D.p D.q = 0) (hx : x ∈ genBd Z) : ¬ HasChartOf φ Z BD d x := by
  rintro ⟨k, _, m, e, ξ, t, P, γ, δ, a, rfl, -, -, h₃, -, -, h₀, h₆, -⟩
  have := projective_of_free_int (E := E) P.D.toPre.X
  have : Subsingleton P.D.toPre.X := Module.finrank_zero_iff.1 (Nat.le_zero.1 (h0 ▸ h₀))
  exact h₆.linearIndependent.ne_zero ⟨0, pos_of_mem h₃ hx⟩ (Subsingleton.elim _ _)
end GlobalTheory.FanChartTest
