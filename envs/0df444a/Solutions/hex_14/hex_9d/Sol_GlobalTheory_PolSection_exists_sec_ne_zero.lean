-- Prove2me | solution 1 for GlobalTheory.PolSection.exists_sec_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:54:45.245375+00:00
-- url     : https://prove2.me/submissions/292ef2f2-0ed2-4e4e-a9ec-1b622108082c

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FiniteOfNotLinearIndependent
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsOfCubeBundleGenerator
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_5e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHighTwistSectionNeZeroStatement
import Definitions.hex_83.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneLeFinrankSecM
import Theorems.hex_c5.hex_76.Thm_GlobalTheory_PolSection_lcg_tw
import Theorems.hex_4f.hex_f5.Thm_GlobalTheory_AbLaw_HighTwist_sec_eq_zero
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f0.hex_23.Thm_GlobalTheory_SecGrowth_sec_eq_zero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.PolSection
open GlobalTheory.SecGrowth
variable {X Y : Scheme.{0}} (L : LB X) (π : Y ⟶ X)
namespace GlobalTheory.PolSection
theorem _root_.solution [IsIntegral Y] (hL : L.IsLB) (N t : ℤ)
    (σ : LB.Sec (tw (L.pull π) (pw (L.pull π) N) t)) (i : (tw (L.pull π) (pw (L.pull π) N) t).ι)
    (hi : σ.f i ≠ 0) :
    ∃ τ : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => π) (fun _ => 1 + N * t)), τ.f ≠ 0 := by
  refine ⟨transSec (M := tw (L.pull π) (pw (L.pull π) N) t)
    (M' := LB.LinComb L (K := Fin 1) (fun _ => π) (fun _ => 1 + N * t))
    (fun j => ((fun _ => j 0), (fun _ => j 0))) (wchart_le_tw L π N t) (lcg_tw L π N t) σ, fun h => hi ?_⟩
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have hc := (LB.isLB_linComb hL (K := Fin 1) (fun _ => π) (fun _ => 1 + N * t)).cover
  have hy : y ∈ ⨆ j, (LB.LinComb L (K := Fin 1) (fun _ => π) (fun _ => 1 + N * t)).U j := by
    rw [hc]; trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
  haveI : Nonempty (LB.wchart L (fun _ : Fin 1 => π) j) := ⟨⟨y, hj⟩⟩
  exact sec_eq_zero σ (wchart_le_tw L π N t j) (congrFun h j) i
end GlobalTheory.PolSection
