-- Prove2me | solution 1 for GlobalTheory.JetBasic.isLocalRing_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T21:02:07.365083+00:00
-- url     : https://prove2.me/submissions/87c62cf8-cfd4-4d5f-8bb6-a451e54fe340

import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_c8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetLocalTruncKerSqAugment
import Theorems.hex_ff.hex_88.Thm_GlobalTheory_JetBasic_jet_const_add_nil
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f1.hex_f2.Thm_GlobalTheory_Forms_IsBalanced_right
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.JetBasic
open MvPolynomial
variable {S : Type} [Field S] {ρ : Type}
namespace GlobalTheory.JetBasic
theorem _root_.solution (m : ℕ) : IsLocalRing (Jet S ρ m) := by
  haveI : Nontrivial (Jet S ρ m) := (jetAug : Jet S ρ m →ₐ[S] S).toRingHom.domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨c, n, hn, rfl⟩ := jet_const_add_nil m x
  by_cases hc : c = 0
  · right
    subst hc
    rw [map_zero, zero_add]
    convert hn.neg.isUnit_add_right_of_commute isUnit_one (Commute.one_right _) using 1
    ring
  · left
    convert hn.isUnit_add_right_of_commute ((isUnit_iff_ne_zero.2 hc).map (algebraMap S (Jet S ρ m))) (Commute.all _ _) using 1
    ring
end GlobalTheory.JetBasic
