-- Prove2me | Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsFractionRingR
-- name    : Development_AbelianVarietyTheory_Definitions_Degenerations_IsFractionRingR
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:07:12.756443+00:00
-- url     : https://prove2.me/theorems/bc6b38cc-34ab-563a-8f76-767d7a156723
-- title:
--   Is Fraction Ring R
-- statement:
--   Definitions and structural lemmas for Is Fraction Ring R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/IsFractionRingR.lean

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_bf.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoreOfIsAbelianScheme
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Theorems.hex_2f.hex_f4.Thm_GlobalTheory_IsAmpleLB_isQProjOver
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_24.hex_91.Thm_GlobalTheory_PrimNorm_isSymmetric_of_hasGen
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_f5.hex_a9.Thm_GlobalTheory_TuplePoint_valR_linComb_g
import Theorems.hex_12.hex_2a.Thm_GlobalTheory_TuplePoint_valR_mul_unit
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_TuplePoint_valR_res_unit
import Theorems.hex_2a.hex_4f.Thm_GlobalTheory_ZJ_isGt_splitExtOfAbelian
import Theorems.hex_c2.hex_7b.Thm_GlobalTheory_exists_gen_neg_of_sym
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_isAbelianScheme_pullback_obj
import Theorems.hex_0f.hex_28.Thm_GlobalTheory_isAmpleLB_of_relAmple_of_isAffine
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_isSemiAbelian_of_isAbelianScheme
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull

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
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.ZH.PreModel
open ReciprocityTheory.ChartRestriction.G.Out Classical GlobalTheory.Points GlobalTheory.TuplePoint
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
theorem isFractionRing_R (S : ThetaSys o Ω) : IsFractionRing S.R Ω :=
  IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, ha, b, hb, h⟩ := S.frac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩
def affModel (S : ThetaSys o Ω) : RatModel o Ω :=
  haveI := isFractionRing_R S
  haveI : Algebra.FiniteType o S.R := (Subalgebra.fg_iff_finiteType _).1 S.fg
  RatModel.ofAffine o Ω S.R
def idIso {X : Scheme.{0}} (L : LB X) : LB.Iso L L := ⟨fun p => L.g p.1 p.2⟩
theorem idIso_isGen {X : Scheme.{0}} {L : LB X} (hL : L.IsLB) : (idIso L).IsGen := by
  refine fun p q => unit_ext fun y hy => ?_
  refine (gm_res _ y _ hy _).trans (Eq.symm ((map_mul _ _ _).trans ((congrArg₂ (· * ·)
    (gm_div L L (𝟙 X) y p q hy) (gm_res _ y _ hy _)).trans ?_)))
  have a := gm_cocycle hL (𝟙 X) y hy.1.1 hy.2.1 hy.2.2
  have b := gm_cocycle hL (𝟙 X) y hy.1.1 hy.1.2 hy.2.2
  show gm (𝟙 X) y _ (L.g p.1 q.1) * (gm (𝟙 X) y _ (L.g p.2 q.2))⁻¹ * gm (𝟙 X) y _ (L.g q.1 q.2) =
    gm (𝟙 X) y _ (L.g p.1 p.2)
  rw [mul_right_comm, a, ← b, mul_inv_cancel_right]
theorem valR_gen {X Y : Scheme.{0}} (L : LB X) (e : Y ⟶ X) (t : LB.Gen (L.pull e)) (ht : t.IsGen)
    {K : Type} [Field K] (y : Sp K ⟶ Y) (i j : L.ι) (hi : Set.range (y ≫ e) ⊆ L.U i) (hj : Set.range (y ≫ e) ⊆ L.U j) :
    valR y _ (t.s fun _ => i).val = valR (y ≫ e) _ (L.g i j).val * valR y _ (t.s fun _ => j).val := by
  have h : ⊤ ≤ y ⁻¹ᵁ (LB.wchart L (K := PUnit) (fun _ => e) (fun _ => i) ⊓ LB.wchart L (K := PUnit) (fun _ => e) (fun _ => j)) :=
    fun z _ => ⟨Set.mem_iInter.2 fun _ => hi ⟨z, rfl⟩, Set.mem_iInter.2 fun _ => hj ⟨z, rfl⟩⟩
  have e1 := congrArg (fun u => valR y _ u.val) (ht (fun _ => i) (fun _ => j))
  refine (valR_res_unit y inf_le_left h _).symm.trans (e1.trans ((valR_mul_unit y h _ _).trans ?_))
  exact congrArg₂ (· * ·) ((valR_linComb_g y L e 1 _ _ h).trans (zpow_one _)) (valR_res_unit y inf_le_right h _)
def pre {S : ThetaSys o Ω} (ρ : S.Real) (c : CubicalStr ρ.P.A ⟨ρ.P.L, ρ.rig, ρ.P.isLB, ρ.rig_gen⟩) :
    ZHPre ρ (affModel S) ⊤ where
  u₀ := (⊤ : (Sp S.R).Opens).ι
  u₀_gen := fun _ h => h
  G := ρ.P.A
  grp := ρ.P.grp
  comm := ρ.P.isAb.comm
  semi := GlobalTheory.isSemiAbelian_of_isAbelianScheme (S := Sp S.R) _ ρ.P.isAb
  dim := ρ.g_eq ▸ ρ.P.smoothDim
  qproj := by
    have := ρ.P.isAb.proper
    have h : LocallyOfFiniteType (spMap (algebraMap o S.R)) := (affModel S).lft
    show IsQProjOver (ρ.P.A.hom ≫ spMap (algebraMap o S.R))
    exact (isAmpleLB_of_relAmple_of_isAffine ρ.P.A ρ.P.isLB ρ.P.ample).isQProjOver _
  φ := pullback.fst _ _
  cart := isGrpPullback_pullback (S := Sp S.R) ρ.P.A _
  L := (⟨ρ.P.L, ρ.rig, ρ.P.isLB, ρ.rig_gen⟩ : RigLB ρ.P.A)
  cub := c
  sym := by
    have := ρ.P.isAb.comm
    exact GlobalTheory.PrimNorm.isSymmetric_of_hasGen (B := ρ.P.A) _ (exists_gen_neg_of_sym globalFns_holds ρ.P.isAb ρ.P.isLB ρ.P.sym)
  w := idIso _
  w_gen := idIso_isGen (LB.isLB_pull ρ.P.isLB _)
  w_rig := by
    intro K _ g x y jP jL hx hy hP hL
    have hs : eSec ρ.P.A ≫ ρ.P.A.hom = 𝟙 _ := Over.w η[ρ.P.A]
    have hxy : x = y := by
      have h : (x ≫ eSec ρ.P.A) ≫ ρ.P.A.hom = (y ≫ eSec ρ.P.A) ≫ ρ.P.A.hom :=
        congrArg (· ≫ ρ.P.A.hom) (hx.symm.trans hy)
      have k : ∀ v : Sp K ⟶ Sp S.R, (v ≫ eSec ρ.P.A) ≫ ρ.P.A.hom = v := fun v =>
        (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) hs).trans (Category.comp_id _))
      exact (k x).symm.trans (h.trans (k y))
    subst hxy
    have h : ⊤ ≤ g ⁻¹ᵁ (LB.wchart ρ.P.L (K := PUnit) (fun _ => pullback.fst ρ.P.A.hom (⊤ : (Sp S.R).Opens).ι) (fun _ => jP) ⊓
        LB.wchart ρ.P.L (K := PUnit) (fun _ => pullback.fst ρ.P.A.hom (⊤ : (Sp S.R).Opens).ι) (fun _ => jL)) :=
      fun z _ => ⟨Set.mem_iInter.2 fun _ => hP ⟨z, rfl⟩, Set.mem_iInter.2 fun _ => hL ⟨z, rfl⟩⟩
    refine (valR_gen ρ.P.L (eSec ρ.P.A) ρ.rig ρ.rig_gen x jP jL (hy ▸ hP) (hy ▸ hL)).trans (congrArg₂ (· * ·) ?_ rfl)
    refine Eq.trans ?_ ((valR_linComb_g g ρ.P.L _ 1 _ _ h).trans (zpow_one _)).symm
    exact congrArg (fun v => valR v (ρ.P.L.U jP ⊓ ρ.P.L.U jL) (ρ.P.L.g jP jL).val) hy.symm
  split := fun z => ⟨_, GlobalTheory.ZJ.isGt_splitExtOfAbelian _ (isAbelianScheme_pullback_obj (S := Sp S.R) _ _ ρ.P.isAb)⟩
end GlobalTheory.ZH.PreModel
end


