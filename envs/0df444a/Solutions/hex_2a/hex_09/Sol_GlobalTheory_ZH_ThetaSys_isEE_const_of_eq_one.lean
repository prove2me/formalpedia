-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.isEE_const_of_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:18:37.804113+00:00
-- url     : https://prove2.me/submissions/5aeeaf23-2ac6-444e-adb1-3edb196e7931

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_58.hex_94.Thm_GlobalTheory_ZH_ThetaSys_Test_mem_E_iff_of_norm_eq_one
import Theorems.hex_5b.hex_70.Thm_GlobalTheory_ZH_RatModel_Cen_norm_val_le_one
import Theorems.hex_ef.hex_b5.Thm_GlobalTheory_ZH_RatModel_norm_val_le_one
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_d9.hex_20.Thm_GlobalTheory_ZH_RatModel_val_zero
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff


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
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
namespace GlobalTheory.ZH.ThetaSys
theorem _root_.solution (hth : ∀ x, S.th x = 1) (hev : ∀ x i, S.ev x i = 1) (M : RatModel o Ω)
    (U₀ : M.Z.Opens) : S.IsEE M U₀ (RatModel.Lat.const M S.J) := by
  refine ⟨fun _ _ => rfl, fun z p _ y y₀ τ hc _ => ?_⟩
  have hE := τ.mem_E_iff_of_norm_eq_one
    (fun x => by rw [show (⟨_, S.th_mem x⟩ : S.R) = 1 from Subtype.ext (hth x), map_one, norm_one])
    fun x i => by rw [show (⟨_, S.ev_mem x i⟩ : S.R) = 1 from Subtype.ext (hev x i), map_one, norm_one]
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact (hE _).2 fun j => hc.norm_val_le_one ((RatModel.Lat.mem_const_iff M).1 hv j)
  · rw [← Finset.univ_sum_single v]
    refine sum_mem fun i _ => ?_
    have e : (Pi.single i (v i) : S.J → PadicAlgCl p) = (⟨v i, (mem_OO_iff _).2 ((hE v).1 hv i)⟩ : OO p) •
        fun j => M.val (gPt p ≫ y) ((Pi.single i 1 : S.J → Ω) j) := by
      funext j
      rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply]
      split_ifs
      · rw [RatModel.val_one]
        exact (_root_.mul_one _).symm
      · rw [RatModel.val_zero, smul_zero]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Submodule.subset_span ⟨i, rfl⟩, rfl⟩)
end GlobalTheory.ZH.ThetaSys
