-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.nu_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:08:41.361954+00:00
-- url     : https://prove2.me/submissions/78f54031-0162-48be-9daf-8e1672c01c38

import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Definitions.hex_e1.hex_a8.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealB
import Theorems.hex_fe.hex_4e.Thm_PositivityTheory_ThKG_Loc_Cone_Id_fixed_cA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_b6.hex_f5.Thm_GlobalTheory_CompanionTheory_FinHeis_Implements_injective
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_b6.hex_4f.Thm_PositivityTheory_ThK_Vac_cA_cA
import Theorems.hex_f1.hex_72.Thm_PositivityTheory_ThK_Vac_sigma_sigma
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.StdDual (codiff codiff_ne_zero)
namespace PositivityTheory.ThKG.Loc.Cone.Id
theorem _root_.solution (h : IsCMExt F E σ) {ν : Chr F E} (hν : ∀ a : (AF F)ˣ, ν (ideleMap F E a) = 1) (z : (AE F E)ˣ) :
    ν (Units.map (cA σ : AE F E →* AE F E) z) = (ν z)⁻¹ := by
  have hσ := PositivityTheory.ThK.Vac.cA_cA (F := F) (PositivityTheory.ThK.Vac.sigma_sigma h)
  set y := z * Units.map (cA σ : AE F E →* AE F E) z with hy
  have f : ∀ u : (AE F E)ˣ, cA σ ((u * Units.map (cA σ : AE F E →* AE F E) u : (AE F E)ˣ) : AE F E) =
      (u * Units.map (cA σ : AE F E →* AE F E) u : (AE F E)ˣ) := fun u => by
    change cA σ (u * cA σ u) = u * cA σ u
    rw [map_mul, hσ, mul_comm]
  obtain ⟨a, ha⟩ := fixed_cA h (f z)
  obtain ⟨b, hb⟩ := fixed_cA h (f z⁻¹)
  have hab : a * b = 1 := by
    apply Algebra.TensorProduct.includeLeft_injective (R := F) (S := F) (A := AF F) (B := E) (algebraMap F E).injective
    change algebraMap (AF F) (AE F E) (a * b) = algebraMap (AF F) (AE F E) 1
    rw [map_mul, ← ha, ← hb, map_one, ← Units.val_mul, map_inv, ← mul_inv, mul_inv_cancel, Units.val_one]
  have : y = ideleMap F E ⟨a, b, hab, (mul_comm b a).trans hab⟩ := Units.ext ha
  have h2 := hν ⟨a, b, hab, (mul_comm b a).trans hab⟩
  rw [← this, hy, map_mul] at h2
  exact eq_inv_of_mul_eq_one_right h2
end PositivityTheory.ThKG.Loc.Cone.Id
