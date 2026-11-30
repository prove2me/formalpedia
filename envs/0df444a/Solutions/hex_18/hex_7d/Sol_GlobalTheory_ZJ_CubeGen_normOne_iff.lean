-- Prove2me | solution 1 for GlobalTheory.ZJ.CubeGen.normOne_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:46:50.629387+00:00
-- url     : https://prove2.me/submissions/694ef4de-8be1-4b4f-8deb-7c126a912296

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFacOfClosedPoint
import Theorems.hex_44.hex_71.Thm_GlobalTheory_ZJ_CubeGen_ev_gm
import Theorems.hex_16.hex_58.Thm_GlobalTheory_ZJ_CubeGen_range_subset_iff
import Theorems.hex_94.hex_df.Thm_GlobalTheory_ZJ_CubeGen_norm_ev_prod
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.CubeGen
variable {X Y Y' : Scheme.{0}} {L : LB X} {ν : Nrm L} {p : ℕ} [Fact p.Prime] {K K' : Type} [Fintype K] [Fintype K']
  {φ : K → (Y ⟶ X)} {ε : K → ℤ} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ}
  {z : Sp (PadicAlgCl p)} {J : (Sp (PadicAlgCl p) ⟶ X) → L.ι}
namespace GlobalTheory.ZJ.CubeGen
theorem _root_.solution (hν : IsNrm L ν) (hJ : Good L z J) {t : LB.Gen (LB.LinComb L φ ε)} (ht : t.IsGen)
    (q : Sp (PadicAlgCl p) ⟶ Y) : NormOne ν t q ↔ nv ν t q z J = 1 := by
  have hm := hJ.mem φ q
  refine ⟨fun h => ?_, fun h j hj => ?_⟩
  · exact (congrArg (fun a => ‖a‖ * _) (ev_gm q z hm _)).trans (h _ ((range_subset_iff q z _).2 hm))
  · have hj' : q z ∈ LB.wchart L φ j := (range_subset_iff q z _).1 hj
    refine Eq.trans ?_ h
    have e : gm q z (LB.wchart L φ j) (t.s j) = _ * val t q z J := gen_trans ht q z hj' hm
    refine (congrArg (fun a => ‖a‖ * _) ((ev_gm q z hj' _).symm.trans (congrArg (fun a => ev z a.val) e))).trans ?_
    rw [nv, Units.val_mul, map_mul, norm_mul, trF, norm_ev_prod, mul_right_comm,
      mul_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    have a : (q ≫ φ k) z ∈ L.U (j k) := Set.mem_iInter.1 hj' k
    have b := hJ (q ≫ φ k)
    rw [← mul_zpow, ev_gm (q ≫ φ k) z (U := L.U (j k) ⊓ L.U (J (q ≫ φ k))) ⟨a, b⟩,
      hν.trans p _ _ _ ((range_subset_iff _ z _).2 a) ((range_subset_iff _ z _).2 b)]
end GlobalTheory.ZJ.CubeGen
