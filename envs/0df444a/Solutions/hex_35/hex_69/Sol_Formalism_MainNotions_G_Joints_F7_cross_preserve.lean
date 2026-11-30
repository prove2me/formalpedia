-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.F7.cross_preserve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:58:05.396432+00:00
-- url     : https://prove2.me/submissions/ec13e594-169f-4f6a-b01b-da94fc6e8b6d

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Theorems.hex_bd.hex_c6.Thm_Formalism_MainNotions_G_Joints_F7_sys_of
import Theorems.hex_a1.hex_7f.Thm_Formalism_MainNotions_G_Joints_F7_comm_big
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_71.hex_0b.Thm_Formalism_MainNotions_G_Joints_DecSys_comm_of_preserve
import Theorems.hex_66.hex_fb.Thm_Formalism_MainNotions_G_Joints_isoSub_map_of_comm
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.F7
open Formalism.MainNotions.G.Joints Formalism.MainNotions.G.GLWeightTheory
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n] (LL : Letters ι)
namespace Formalism.MainNotions.G.Joints.F7
theorem _root_.solution (D : Formalism.BasicNotions.D7) {N : ℕ} (Ss : Fin N → Set ι) (hmono : Monotone Ss)
    (ee : Fin N → (Fin n → ℤ) → Module.End K (MvPolynomial (ι × Fin n) K))
    (hee : ∀ i lam, IsIsoProj (glOps K n LL (Ss i)) lam (ee i lam)) :
    ∀ i j, i ≠ j → ∀ mu nu, ∀ x ∈ isoSub (glOps K n LL (Ss j)) nu, ee i mu x ∈ isoSub (glOps K n LL (Ss j)) nu := by
  have key : ∀ i j, i < j → ∀ mu nu, ∀ x ∈ isoSub (glOps K n LL (Ss j)) nu,
      ee i mu x ∈ isoSub (glOps K n LL (Ss j)) nu := by
    intro i j hij mu nu x hx
    exact isoSub_map_of_comm (glOps K n LL (Ss j)) (ee i mu)
      (fun a b y => (comm_big LL D (hmono hij.le) (ee i) (hee i) mu a b y).symm) nu x hx
  intro i j hij mu nu x hx
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h mu nu x hx
  · have hc := (sys_of LL D (Ss i) (ee i) (hee i)).comm_of_preserve (ee j nu) (fun mu' => key j i h nu mu') mu x
    rw [(hee j nu).1 x hx] at hc
    rw [← hc]
    exact (sys_of LL D (Ss j) (ee j) (hee j)).mem nu _
end Formalism.MainNotions.G.Joints.F7
