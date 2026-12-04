-- Prove2me | solution 1 for GlobalTheory.FormalGeneric.exists_isRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:45:26.378153+00:00
-- url     : https://prove2.me/submissions/75685736-6b37-4498-bed5-0a5d189675bd

import Theorems.hex_36.hex_92.Thm_P2M_GlobalTheory_adicLevelMap___951f147d84c7
import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePoints
import Theorems.hex_98.hex_8e.Thm_GlobalTheory_FormalGeneric_exists_unit_levels
import Theorems.hex_c3.hex_11.Thm_GlobalTheory_FormalGeneric_exists_level_iso
import Theorems.hex_52.hex_a2.Thm_GlobalTheory_FormalGeneric_gw_thickMap
import Theorems.hex_94.hex_77.Thm_GlobalTheory_Algebraise_fstG_hom
import Theorems.hex_24.hex_3f.Thm_GlobalTheory_Algebraise_thickMap_fstG
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_95.hex_39.Thm_GlobalTheory_FormalPoint_exists_factor_level
import Theorems.hex_3a.hex_6b.Thm_GlobalTheory_FormalPoint_reduction_fstG
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalGeneric
open SectionRingIso (vl ch mem_ch)
open FormalPoint
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegData R I}
  {A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G G' : Over (Spec (CommRingCat.of R))}
  [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] (U : UnifPre I D A G) (U' : UnifPre I D' A' G')
variable {Φ : D'.toPre.P.A.left ⟶ D.toPre.P.A.left} (w : LB.Iso D'.toPre.P.L (D.toPre.P.L.pull Φ))
  (h : ∀ e, (thickObj R I e G').left ⟶ (thickObj R I e G).left)
  {B : Type} [CommRing B] [Algebra R B] (g' : Spec (CommRingCat.of B) ⟶ G'.left)
  (g : Spec (CommRingCat.of B) ⟶ G.left) (jL : U.LG.L.ι) (jL' : U'.LG.L.ι)
namespace GlobalTheory.FormalGeneric
theorem _root_.solution [IsAdicComplete (I.map (algebraMap R B)) B] (hw : w.IsGen)
    (hh : ∀ e, thickMap R I e G' ≫ h (e + 1) = h e ≫ thickMap R I e G)
    (hp : ∀ e, (U'.gt e).pG.left ≫ Φ = h e ≫ (U.gt e).pG.left)
    (hg' : g' ≫ G'.hom = Spec.map (CommRingCat.ofHom (algebraMap R B))) (c' : ⊤ ≤ g' ⁻¹ᵁ U'.LG.L.U jL')
    (c : ⊤ ≤ g ⁻¹ᵁ U.LG.L.U jL)
    (hgg : ∀ (e : ℕ) (Z : Scheme.{0}) (ρ : Z ⟶ Spec (CommRingCat.of B)) (r : Z ⟶ (thickObj R I e G').left),
      r ≫ (fstG I e G').left = ρ ≫ g' → r ≫ h e ≫ (fstG I e G).left = ρ ≫ g) :
    ∃ v, IsRatio U U' w h g' jL jL' v := by
  let y : Over.mk (spMap (algebraMap R B)) ⟶ G' := Over.homMk g' hg'
  have hy : ∀ e, reduction I y e ≫ (fstG I e G').left = adicLevelι (I.map (algebraMap R B)) (e + 1) ≫ g' :=
    fun e => reduction_fstG I y e
  have m₁ : ∀ e z, (fstG I e G').left (reduction I y e z) ∈ U'.LG.L.U jL' := fun e z =>
    (congrArg (fun q => q z ∈ U'.LG.L.U jL') (hy e)).mpr (c' trivial)
  have m₂ : ∀ e z, (fstG I e G).left (h e (reduction I y e z)) ∈ U.LG.L.U jL := fun e z =>
    (congrArg (fun q => q z ∈ U.LG.L.U jL) (hgg e _ _ _ (hy e))).mpr (c trivial)
  choose u hu using fun e => exists_level_iso D.toPre.P.isLB D'.toPre.P.isLB U.LG.isLB U'.LG.isLB (hp e) w (U.w e)
    (U'.w e) hw (U.w_gen e) (U'.w_gen e)
  have hO : ∀ e, ⊤ ≤ reduction I y e ⁻¹ᵁ (((U.LG.L.pull (fstG I e G).left).pull (h e)).U (fun _ _ => jL) ⊓
      (U'.LG.L.pull (fstG I e G').left).U (fun _ => jL')) := fun e z _ =>
    ⟨mem_pull.2 (mem_pull.2 (m₂ e z)), mem_pull.2 (m₁ e z)⟩
  obtain ⟨ve, hve⟩ : ∃ ve : ∀ e : ℕ, Γ(Spec (CommRingCat.of (B ⧸ I.map (algebraMap R B) ^ (e + 1))), ⊤)ˣ,
      ∀ (e : ℕ) (Z : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of (B ⧸ I.map (algebraMap R B) ^ (e + 1)))) (z : Z),
        gm q z ⊤ (ve e) = Geo.Tor.gw (u e) (q ≫ reduction I y e) z (fun _ => jL) (fun _ => jL') :=
    ⟨fun e => res (hO e) (pullU (reduction I y e) _ ((u e).s (fun _ _ => jL, fun _ => jL'))), fun e Z q z =>
      (gm_res q z (hO e) trivial _).trans (gm_pull q (reduction I y e) z _ (hO e trivial) _)⟩
  have cu : ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e G').left) (z : Z),
      (fstG I e G).left (h e (r z)) ∈ U.LG.L.U jL → (fstG I e G').left (r z) ∈ U'.LG.L.U jL' →
      Geo.Tor.gw (u (e + 1)) (r ≫ thickMap R I e G') z (fun _ => jL) (fun _ => jL') =
        Geo.Tor.gw (u e) r z (fun _ => jL) (fun _ => jL') := by
    intro e Z r z a₃ a₄
    obtain ⟨jM, a₁⟩ := exists_chart D.toPre.P.isLB (Φ ((U'.gt e).pG.left (r z)))
    obtain ⟨jM', a₂⟩ := exists_chart D'.toPre.P.isLB ((U'.gt e).pG.left (r z))
    have k₁ : (r ≫ thickMap R I e G') ≫ (U'.gt (e + 1)).pG.left = r ≫ (U'.gt e).pG.left := by
      rw [Category.assoc, U'.gt_q]
    have k₂ : (r ≫ thickMap R I e G') ≫ h (e + 1) = (r ≫ h e) ≫ thickMap R I e G := by
      rw [Category.assoc, Category.assoc, hh]
    have k₃ : ((r ≫ thickMap R I e G') ≫ h (e + 1)) ≫ (fstG I (e + 1) G).left = (r ≫ h e) ≫ (fstG I e G).left := by
      rw [k₂, Category.assoc, Algebraise.thickMap_fstG]
    have k₄ : (r ≫ thickMap R I e G') ≫ (fstG I (e + 1) G').left = r ≫ (fstG I e G').left := by
      rw [Category.assoc, Algebraise.thickMap_fstG]
    have a := hu (e + 1) Z (r ≫ thickMap R I e G') z jM jM' jL jL'
      ((congrArg (fun q : Z ⟶ _ => Φ (q z) ∈ D.toPre.P.L.U jM) k₁).mpr a₁)
      ((congrArg (fun q : Z ⟶ _ => q z ∈ D'.toPre.P.L.U jM') k₁).mpr a₂)
      ((congrArg (fun q : Z ⟶ _ => q z ∈ U.LG.L.U jL) k₃).mpr a₃)
      ((congrArg (fun q : Z ⟶ _ => q z ∈ U'.LG.L.U jL') k₄).mpr a₄)
    have a₅ : (U.gt e).pG.left ((r ≫ h e) z) ∈ D.toPre.P.L.U jM :=
      (congrArg (fun q => q (r z) ∈ D.toPre.P.L.U jM) (hp e)).mp a₁
    rw [k₁, k₂, gw_thickMap U' e r z jM' jL' a₂ a₄, gw_thickMap U e (r ≫ h e) z jM jL a₅ a₃] at a
    exact mul_left_cancel (a.symm.trans (hu e Z r z jM jM' jL jL' a₁ a₂ a₃ a₄))
  obtain ⟨v, hv⟩ := exists_unit_levels (I.map (algebraMap R B)) ve fun e z => by
    have h₁ : adicLevelMap (I.map (algebraMap R B)) (Nat.le_succ (e + 1)) ≫ reduction I y (e + 1) =
        reduction I y e ≫ thickMap R I e G' := by
      rw [← cancel_mono (fstG I (e + 1) G').left, Category.assoc, Category.assoc, hy, Algebraise.thickMap_fstG, hy,
        (reassoc_of% _root_.P2M_GlobalTheory_adicLevelMap___951f147d84c7)]
    rw [hve, hve, h₁, Category.id_comp]
    exact cu e _ _ z (m₂ e z) (m₁ e z)
  refine ⟨v, fun e Z ρ r z jM jM' hr a₁ a₂ a₃ a₄ => ?_⟩
  have w₀ : ρ ≫ spMap (algebraMap R B) = (r ≫ (thickObj R I e G').hom) ≫ thick R I e := by
    have hg'' : g' ≫ G'.hom = spMap (algebraMap R B) := hg'
    rw [← hg'', ← Category.assoc, ← hr, Category.assoc, Algebraise.fstG_hom, Category.assoc]
  obtain ⟨l, rfl⟩ := exists_factor_level I (algebraMap R B) ρ _ w₀
  obtain rfl : r = l ≫ reduction I y e := by
    rw [← cancel_mono (fstG I e G').left, Category.assoc, hy]
    exact hr.trans (Category.assoc _ _ _)
  rw [hv, hve]
  exact hu e Z _ z jM jM' jL jL' a₁ a₂ a₃ a₄
end GlobalTheory.FormalGeneric
