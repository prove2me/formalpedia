-- Prove2me | solution 1 for GlobalTheory.T.levelCover_fibre_torsor_trivial_level_changes
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:58:34.981412+00:00
-- url     : https://prove2.me/submissions/c465e886-c31d-4f5d-aa2e-66eb5e7f5c72

import Mathlib
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverFibreTorsorTrivialLevelChanges
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverFibreTorsorTrivialLevelChangesStatement
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_c2.hex_dc.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrTan_frTanBasis_holds
import Theorems.hex_1b.hex_ab.Thm_GlobalTheory_LevCover_levelCover_noetherian
import Theorems.hex_37.hex_2c.Thm_GlobalTheory_LevOrbit_exists_gam_of_sim
import Theorems.hex_a4.hex_b7.Thm_GlobalTheory_LevelActionOfLifts_levR_congr
import Theorems.hex_48.hex_b8.Thm_GlobalTheory_LevelCover_baseOf_rho
import Theorems.hex_53.hex_95.Thm_GlobalTheory_LevelCover_baseOf_zeta
import Theorems.hex_27.hex_e6.Thm_GlobalTheory_LevelCover_iso_cover
import Theorems.hex_ba.hex_f8.Thm_GlobalTheory_LevelCover_represents_pullback
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_73.hex_c4.Thm_GlobalTheory_LevelCover_sec_cancel
import Theorems.hex_12.hex_b1.Thm_GlobalTheory_LevelCover_sec_pow
import Theorems.hex_a3.hex_4e.Thm_GlobalTheory_LevelCover_spMap_inclusion_self
import Theorems.hex_7c.hex_bb.Thm_GlobalTheory_LevelFibre_sec_w
import Theorems.hex_b5.hex_e7.Thm_GlobalTheory_LevelFibre_sub_mem_of_inGam
import Theorems.hex_d2.hex_cd.Thm_GlobalTheory_LevelFree_eta_injective
import Theorems.hex_3a.hex_5d.Thm_GlobalTheory_LevelFree_one_left_congr
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Moduli_LevelAction_similitude_acts
import Theorems.hex_6f.hex_ae.Thm_GlobalTheory_ObjMaps_id_comp_cancel
import Theorems.hex_02.hex_ec.Thm_GlobalTheory_OverMove_exists_fib
import Theorems.hex_c1.hex_95.Thm_GlobalTheory_OverMove_exists_objMap
import Theorems.hex_8c.hex_36.Thm_GlobalTheory_OverMove_gs_of_secMaps
import Theorems.hex_b0.hex_22.Thm_GlobalTheory_OverMove_gw_triangle
import Theorems.hex_ad.hex_31.Thm_GlobalTheory_OverMove_pow_left_comp
import Theorems.hex_b0.hex_61.Thm_GlobalTheory_OverMove_rigIso_of
import Theorems.hex_07.hex_c1.Thm_GlobalTheory_SimAlg_sim_group
import Theorems.hex_fe.hex_1b.Thm_GlobalTheory_T_abelianScheme_hom_eq_of_tangent_eq
import Theorems.hex_61.hex_99.Thm_GlobalTheory_T_abelianScheme_laws_unconditional
import Theorems.hex_26.hex_5e.Thm_GlobalTheory_T_framedPointMove_calculus
import Theorems.hex_2f.hex_dc.Thm_GlobalTheory_T_levMove_comp_r_eq_of_trivial_mod
import Theorems.hex_8e.hex_d5.Thm_GlobalTheory_exists_levelMap
import Theorems.hex_a9.hex_9e.Thm_GlobalTheory_exists_obj_twist_by_similitude
import Theorems.hex_d0.hex_d7.Thm_GlobalTheory_frOver_of_square_of_frMove
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_levelMap_fibre_orbit
import Theorems.hex_d7.hex_a6.Thm_GlobalTheory_levelMaps_of_parts
import Theorems.hex_e2.hex_f2.Thm_GlobalTheory_moduli_rep_of_base
import Theorems.hex_ad.hex_e7.Thm_GlobalTheory_obj_isAbelianScheme_dim_rigidified_sym
import Theorems.hex_b2.hex_1e.Thm_GlobalTheory_obj_lower_level
import Theorems.hex_26.hex_f2.Thm_GlobalTheory_obj_pull
import Theorems.hex_6d.hex_fa.Thm_GlobalTheory_obj_rigid_closed
import Theorems.hex_b4.hex_ef.Thm_GlobalTheory_sabMap_eq_of_level_eq
import Theorems.hex_0a.hex_43.Thm_GlobalTheory_tateIso_differ_by_similitude
import Theorems.hex_8b.hex_5b.Thm_P2M_GlobalTheory_LevelCover_spMap_id__a96cf4ec904c
import Theorems.hex_fb.hex_e7.Thm_P2M_GlobalTheory_LevelFibre_spMap_id__1667273981db
import Theorems.hex_0b.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_of_proper
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_87.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Out_PullGtPf_isMonHom_of_grpPullback
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open scoped WithZero
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
section Frames
end Frames
end Formalism.L2.Pj
end
end
section
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open Module
section Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
variable {G : Over X0} [GrpObj G]
section Comb
variable [IsCommMonObj G]
end Comb
end Tan
end Formalism.L2.Pj
end
end
section
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open Module
section TanSAB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
variable {t x0}
end TanSAB
end Formalism.L2.Pj
end
end
section
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open Module
section Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
variable {G : Over X0} [GrpObj G]
end Tan
end Formalism.L2.Pj
end
end
section
noncomputable section
namespace GlobalTheory.LevelFree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LevPull
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
theorem sections_eq {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G) [IsProper G.hom]
    {ρ ρ' : X ⟶ X} {F F' : G.left ⟶ G.left} (h : IsGrpPullback G G ρ F) (h' : IsGrpPullback G G ρ' F')
    {k : Type} [Field k] [CharZero k] (x : Sp k ⟶ X) (hx : x ≫ ρ = x ≫ ρ')
    (ht : ∀ w : overAt x (DualNumber k) ⟶ G, smT x 0 w = 1 → w.left ≫ F = w.left ≫ F')
    (s : Over.mk x ⟶ G) : s.left ≫ F = s.left ≫ F' := by
  have pA : IsGrpPullback (fib G x) G x (pullback.fst G.hom x) := isGrpPullback_pullback G x
  have pB : IsGrpPullback (fib G (x ≫ ρ)) G (x ≫ ρ) (pullback.fst G.hom (x ≫ ρ)) := isGrpPullback_pullback G (x ≫ ρ)
  have c₁ : IsGrpPullback (fib G x) G (x ≫ ρ) (pullback.fst G.hom x ≫ F) := IsGrpPullback.comp pA h
  have c₂ : IsGrpPullback (fib G x) G (x ≫ ρ) (pullback.fst G.hom x ≫ F') := hx ▸ IsGrpPullback.comp pA h'
  let f : fib G x ⟶ fib G (x ≫ ρ) := Over.homMk (pullback.lift (pullback.fst G.hom x ≫ F) (pullback.snd G.hom x) c₁.1.w) (pullback.lift_snd _ _ _)
  let f' : fib G x ⟶ fib G (x ≫ ρ) := Over.homMk (pullback.lift (pullback.fst G.hom x ≫ F') (pullback.snd G.hom x) c₂.1.w) (pullback.lift_snd _ _ _)
  have ef : f.left ≫ pullback.fst G.hom (x ≫ ρ) = pullback.fst G.hom x ≫ F := pullback.lift_fst _ _ _
  have ef' : f'.left ≫ pullback.fst G.hom (x ≫ ρ) = pullback.fst G.hom x ≫ F' := pullback.lift_fst _ _ _
  haveI : IsMonHom f := ReciprocityTheory.ChartRestriction.G.Out.PullGtPf.isMonHom_of_grpPullback c₁ pB (𝟙 G) f (by simpa using ef)
  haveI : IsMonHom f' := ReciprocityTheory.ChartRestriction.G.Out.PullGtPf.isMonHom_of_grpPullback c₂ pB (𝟙 G) f' (by simpa using ef')
  have hA : IsAbelianScheme (fib G x) := by
    haveI : IsProper (fib G x).hom := inferInstanceAs (IsProper (pullback.snd G.hom x))
    exact AbelianSchemeGerms.isAbelianScheme_of_proper _ (IsSemiAbelian.pullback x G hG)
  have hB : IsAbelianScheme (fib G (x ≫ ρ)) := by
    haveI : IsProper (fib G (x ≫ ρ)).hom := inferInstanceAs (IsProper (pullback.snd G.hom (x ≫ ρ)))
    exact AbelianSchemeGerms.isAbelianScheme_of_proper _ (IsSemiAbelian.pullback (x ≫ ρ) G hG)
  haveI : IsCommMonObj (fib G x) := hA.comm
  haveI : IsCommMonObj (fib G (x ≫ ρ)) := hB.comm
  have key : f = f' := by
    refine GlobalTheory.T.abelianScheme_hom_eq_of_tangent_eq k _ _ hA hB f f' fun v hv => ?_
    let w : overAt x (DualNumber k) ⟶ G := Over.homMk (v.left ≫ pullback.fst G.hom x) (by
      have e := Over.w v
      show (v.left ≫ pullback.fst G.hom x) ≫ G.hom = spMap (algebraMap k (DualNumber k)) ≫ x
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      have e' : v.left ≫ pullback.snd G.hom x = spMap (algebraMap k (DualNumber k)) ≫ 𝟙 (Sp k) := e
      rw [e', Category.comp_id])
    have hw : smT x 0 w = 1 := by
      apply Over.OverMorphism.ext
      have e₁ : (smT x 0 w).left = (smT (𝟙 (Sp k)) 0 v).left ≫ pullback.fst G.hom x := by
        simp only [smT_left, w, Over.homMk_left, Category.assoc]
      rw [e₁, hv]
      have e₂ := congrArg (fun z => z.left) (map_one (pushHom pA (overAt (𝟙 (Sp k)) (DualNumber k))))
      refine e₂.trans (one_left_congr ?_)
      simp
    have e := ht w hw
    apply Over.OverMorphism.ext
    refine pB.1.hom_ext ?_ ?_
    · simp only [Over.comp_left, Category.assoc]
      rw [ef, ef']
      simpa [w] using e
    · rw [Over.w, Over.w]
  let a : Over.mk (𝟙 (Sp k)) ⟶ fib G x := Over.homMk (pullback.lift s.left (𝟙 _) (by simpa using Over.w s)) (pullback.lift_snd _ _ _)
  have ea : a.left ≫ pullback.fst G.hom x = s.left := pullback.lift_fst _ _ _
  have e1 : a.left ≫ f.left ≫ pullback.fst G.hom (x ≫ ρ) = s.left ≫ F := by
    rw [ef, ← Category.assoc, ea]
  have e2 : a.left ≫ f'.left ≫ pullback.fst G.hom (x ≫ ρ) = s.left ≫ F' := by
    rw [ef', ← Category.assoc, ea]
  rw [← e1, ← e2, key]
end GlobalTheory.LevelFree
end
end
section
noncomputable section
namespace GlobalTheory.LevelFree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LevPull
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
theorem move_unique : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l), 1 ≤ Dw.p + Dw.q → l.A = 1 → ∀ (lift : Gam Dw l → Dw.La →ₗ[𝓞 E] Dw.La), IsLift lift → ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] (y y' : FrPt Xo c k) (g g' : Gam Dw l), levR (lift g, LinearMap.id) y y' → levR (lift g', LinearMap.id) y y' → g = g' := by
  intro E _ _ _ H Dw l Xo c _ _ lift hl k _ _ _ y y' g g' h h'
  obtain ⟨ρ, ν, -, hm, hf⟩ := h
  obtain ⟨ρ', ν', -, hm', hf'⟩ := h'
  haveI : CharZero k := charZero_of_injective_algebraMap (algebraMap c.F k).injective
  haveI : IsProper Xo.univ.t.G.hom := Xo.univ.proper
  have hx : y.x ≫ ρ = y.x ≫ ρ' := hf.1.symm.trans hf'.1
  have hu : ∀ τ i, y.u τ i ≫ ν.φ = y.u τ i ≫ ν'.φ := fun τ i => (hf.2.1 τ i).symm.trans (hf'.2.1 τ i)
  have ht : ∀ w : overAt y.x (DualNumber k) ⟶ Xo.univ.t.G, smT y.x 0 w = 1 → w.left ≫ ν.φ = w.left ≫ ν'.φ := by
    intro w hw
    have hT : IsTanAt y.x w.left := isTanAtG_of (t := Xo.univ.t) w hw
    obtain ⟨a, ⟨u, hu1, hu2⟩, -⟩ := Formalism.MainNotions.ModuliIntegralCharts.H1.FrTan.frTanBasis_holds Xo c k y w.left hT
    let P := pushAt ν.cart (overAt y.x (DualNumber k)) ((overAt y.x (DualNumber k)).hom ≫ ρ) rfl
    let P' := pushAt ν'.cart (overAt y.x (DualNumber k)) ((overAt y.x (DualNumber k)).hom ≫ ρ)
      (by simp only [Over.mk_hom, Category.assoc, hx])
    have e₁ : ∀ i, P (u i) = P' (u i) := fun i => by
      apply Over.OverMorphism.ext
      show (u i).left ≫ ν.φ = (u i).left ≫ ν'.φ
      rw [hu1, Category.assoc, Category.assoc, hu]
    have e₂ : P (List.ofFn u).prod = P' (List.ofFn u).prod := by
      rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      congr 2
      exact funext e₁
    have e₃ := congrArg (fun z => z.left) e₂
    have e₄ : ((List.ofFn u).prod).left ≫ ν.φ = ((List.ofFn u).prod).left ≫ ν'.φ := e₃
    rw [hu2] at e₄
    exact e₄
  have hs := sections_eq Xo.univ.t.semi ν.cart ν'.cart y.x hx ht
  have tl : (toUnit (Over.mk y.x)).left = y.x := by simpa using Over.w (toUnit (Over.mk y.x))
  have hη : ∀ a, toUnit (Over.mk y.x) ≫ Xo.univ.eta (lift g a) = toUnit (Over.mk y.x) ≫ Xo.univ.eta (lift g' a) := by
    intro a
    have e₁ : (toUnit (Over.mk y.x) ≫ Xo.univ.eta (lift g a)).left ≫ ν.φ = y.x ≫ ρ ≫ (Xo.univ.eta a).left := by
      rw [Over.comp_left, tl, Category.assoc, ← hm.2.1 a]
    have e₂ : (toUnit (Over.mk y.x) ≫ Xo.univ.eta (lift g' a)).left ≫ ν'.φ = y.x ≫ ρ' ≫ (Xo.univ.eta a).left := by
      rw [Over.comp_left, tl, Category.assoc, ← hm'.2.1 a]
    apply Over.OverMorphism.ext
    refine ν.cart.1.hom_ext ?_ ?_
    · rw [e₁, hs, e₂, ← Category.assoc, ← Category.assoc, hx]
    · rw [Over.w, Over.w]
  have hz : ∀ a, lift g a - lift g' a ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La) := by
    intro a
    refine eta_injective Xo y.x ((algebraMap c.F k).comp (IntermediateField.inclusion c.le).toRingHom) y.x_over _ ?_
    have e : toUnit (Over.mk y.x) ≫ Xo.univ.eta (lift g a) =
        (toUnit (Over.mk y.x) ≫ Xo.univ.eta (lift g a - lift g' a)) * (toUnit (Over.mk y.x) ≫ Xo.univ.eta (lift g' a)) := by
      rw [← MonObj.comp_mul, ← Xo.univ.eta_add, sub_add_cancel]
    rw [hη a] at e
    exact (mul_eq_right.1 e.symm)
  refine LinearEquiv.ext fun q => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have e₁ := LinearMap.congr_fun (hl g) a
  have e₂ := LinearMap.congr_fun (hl g') a
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearEquiv.coe_coe] at e₁ e₂
  rw [← e₁, ← e₂]
  exact (Submodule.Quotient.eq _).2 (hz a)
end GlobalTheory.LevelFree
end
end
section
open CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LevPull
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.levelStructureChange_framedGeometricPoint_unique : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l), 1 ≤ Dw.p + Dw.q → l.A = 1 → ∀ (lift : Gam Dw l → Dw.La →ₗ[𝓞 E] Dw.La), IsLift lift → ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] (y y' : FrPt Xo c k) (γ γ' : Gam Dw l), levR (lift γ, LinearMap.id) y y' → levR (lift γ', LinearMap.id) y y' → γ = γ' := by
  first | exact @GlobalTheory.LevelFree.move_unique | exact GlobalTheory.LevelFree.move_unique | (intros; apply GlobalTheory.LevelFree.move_unique <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.ObjDim
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {B : Type}
  [CommRing B] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
end GlobalTheory.ObjDim
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
namespace OverMove
section Triple
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S₂ T : Scheme.{0}}
variable {D : Datum H} {l l₂ : Level H} {Xo : Moduli D l} {Xo₂ : Moduli D l₂}
theorem fib_move (hL : Laws) (hd : l.Dvd l₂) {k : Type} [Field k] {s : Sp k ⟶ Sp (KA l)} {o : Obj D l (baseKA l) s}
    {x x' : Sp k ⟶ Xo₂.X} {n : SABMap o.t Xo₂.univ.t x} {n' : SABMap o.t Xo₂.univ.t x'} (hn : Fib o n) (hn' : Fib o n')
    {r : Xo₂.X ⟶ Xo.X} {m : SABMap Xo₂.univ.t Xo.univ.t r} (hm : Lev m) {g : Sim D} (hg : g.InGam l l₂)
    {ρ : Xo₂.X ⟶ Xo₂.X} (ν : SABMap Xo₂.univ.t Xo₂.univ.t ρ)
    (hν : ∀ a, (Xo₂.univ.eta (g.f l₂.M a)).left ≫ ν.φ = ρ ≫ (Xo₂.univ.eta a).left)
    (hx : x' = x ≫ ρ) : n'.φ = n.φ ≫ ν.φ := by
  subst hx
  obtain ⟨n₂, hn₂⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ ν n
  obtain ⟨q, hq⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ m n₂
  obtain ⟨q', hq'⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ m n'
  have hfix : ∀ a, (Xo₂.univ.eta (g.f l₂.M a) ^ (l₂.M / l.M)).left = (Xo₂.univ.eta a ^ (l₂.M / l.M)).left := fun a => by
    apply m.cart.1.hom_ext
    · refine (hm.1 _).trans (Eq.trans ?_ (hm.1 _).symm)
      rw [← sub_add_cancel (g.f l₂.M a) a, Xo.univ.eta_add,
        Xo.univ.eta_ker _ (LevelFibre.sub_mem_of_inGam hd hg a), _root_.one_mul]
    · rw [LevelFibre.sec_w, LevelFibre.sec_w]
  have e : q'.φ = q.φ := sabMap_eq_of_level_eq hL obj_isAbelianScheme_dim_rigidified_sym E H D l _ _ _ _ _ _ _ _
    Xo.univ o _ (Or.inl inferInstance) q' q fun a => ⟨_, rfl, by
      rw [hq, hq', hn₂, ← Category.assoc, ← Category.assoc, ← Category.assoc, hn.1, hn'.1, ← hfix,
        Category.assoc x, pow_left_comp ν (hν a), hfix, Category.assoc x, Category.assoc x ρ, Category.assoc x]⟩
  apply m.cart.1.hom_ext
  · exact hq'.symm.trans (e.trans (hq.trans (by rw [hn₂])))
  · rw [← hn₂]; exact n'.cart.1.w.trans n₂.cart.1.w.symm
end Triple
end OverMove
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
open OverMove
theorem exists_levMove_of_frOver : Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n), @ToroidalLevelCompatibility E _ _ _ H Dw → l.Dvd d.l₂ → d.l₂.M = l.M * d.pd → d.EtaOK → ∀ (r' : d.Xo₂.X ⟶ Xo.X) (m' : SABMap d.Xo₂.univ.t Xo.univ.t r'), DeltaDat.EtaOK { d with r := r', m := m' } → ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] [Algebra d.c₂.F k], (∀ a : c.F, algebraMap d.c₂.F k (d.eF a) = algebraMap c.F k a) → ∀ (y : FrPt Xo c k) (y₂ y₂' : FrPt d.Xo₂ d.c₂ k), FrOver d y₂ y → FrOver { d with r := r', m := m' } y₂' y → ∃ (g : Sim Dw) (ρ : d.Xo₂.X ≅ d.Xo₂.X) (ν : SABMap d.Xo₂.univ.t d.Xo₂.univ.t ρ.hom), g.InGam l d.l₂ ∧ d.Xo₂.LevAut g ρ ∧ IsLevMove ρ.hom ν (g.f d.l₂.M) (g.f d.l₂.A) ∧ FrMove ρ.hom ν y₂ y₂' := by
  intro hL E _ _ _ H Dw l Xo c n d hN hd hM hE r' m' hE' k _ _ _ _ hk y y₂ y₂' h h'
  have hpd : d.pd = d.l₂.M / l.M := by
    rw [hM, Nat.mul_div_cancel_left _ (lt_of_lt_of_le (by norm_num) l.three_le)]
  have L₁ : Lev d.m := ⟨hpd ▸ hE.1, hE.2⟩
  have L₂ : Lev m' := ⟨hpd ▸ hE'.1, hE'.2⟩
  obtain ⟨r₀, jK, m₀, hj, hs, e₁, e₂, -, hF⟩ := hN l d.l₂ Xo d.Xo₂ hd
  have L₀ : Lev m₀ := ⟨e₁, e₂⟩
  obtain ⟨rF, f₁, f₂, -, -, -, hfib⟩ := hF c d.c₂ d.hF.symm
  obtain ⟨o, ⟨p⟩⟩ := obj_pull E H Dw l _ _ (baseKA l) (baseKA l) (RingHom.id _) _ _ Xo.s (y.x ≫ Xo.s) y.x rfl rfl
    (by rw [LevelFibre.spMap_id', Category.comp_id]) Xo.univ
  obtain ⟨hx, hu, w₀, pm, t, g₀, ρ₀, pa, pb, sm, ht⟩ := h
  obtain ⟨hx', hu', w₀', pm', t', g₀', ρ₀', pa', pb', sm', ht'⟩ := h'
  obtain ⟨u, hφ, F₁⟩ := exists_fib p L₁ hx
  obtain ⟨u', hφ', F₂⟩ := exists_fib p L₂ (x := y₂'.x) hx'
  have base : ∀ (z : FrPt d.Xo₂ d.c₂ k) (v : SABMap o.t d.Xo₂.univ.t z.x), Fib o v → z.x ≫ r₀ = y.x := by
    intro z v hv
    obtain ⟨q, -⟩ := exists_objMap hv L₀
    refine (Xo.rep (Sp k) (y.x ≫ Xo.s) inferInstance o).unique ⟨?_, ⟨q⟩⟩ ⟨rfl, ⟨p⟩⟩
    rw [Category.assoc, hs, ← Category.assoc, z.x_over, y.x_over, sOf, sOf, ← Geo.Tor.spMap_comp]
    congr 1
    ext a
    refine Eq.trans (congrArg (algebraMap d.c₂.F k) (Subtype.ext ?_)) (hk (IntermediateField.inclusion c.le a))
    exact hj a
  have lw : ∀ z : FrPt d.Xo₂ d.c₂ k, z.x ≫ d.Xo₂.s =
      spMap (algebraMap d.c₂.F k) ≫ spMap (IntermediateField.inclusion d.c₂.le).toRingHom := fun z =>
    z.x_over.trans (Geo.Tor.spMap_comp _ _)
  obtain ⟨⟨g, ρ, hg, hρ, -, hy⟩, -⟩ := hfib k (pullback.lift _ _ (lw y₂)) (pullback.lift _ _ (lw y₂')) (by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, f₁, pullback.lift_fst_assoc, pullback.lift_fst_assoc, base y₂ u F₁,
        base y₂' u' F₂]
    · rw [Category.assoc, Category.assoc, f₂, pullback.lift_snd_assoc, pullback.lift_snd_assoc])
  rw [pullback.lift_fst, pullback.lift_fst_assoc] at hy
  obtain ⟨hρs, ν, hν, hνA⟩ := id hρ
  have hmv : u'.φ = u.φ ≫ ν.φ := fib_move hL hd F₁ F₂ L₀ hg ν hν hy
  refine ⟨g, ρ, ν, hg, hρ, ⟨hρs, hν, hνA⟩, hy, fun τ i => ?_, ?_⟩
  · have a₁ := u.cart.1.lift_fst _ _ (y₂.tan τ i).1
    have a₂ := u.cart.1.lift_snd _ _ (y₂.tan τ i).1
    have b₁ := u'.cart.1.lift_fst _ _ (y₂'.tan τ i).1
    have b₂ := u'.cart.1.lift_snd _ _ (y₂'.tan τ i).1
    generalize u.cart.1.lift _ _ (y₂.tan τ i).1 = v at a₁ a₂
    generalize u'.cart.1.lift _ _ (y₂'.tan τ i).1 = v' at b₁ b₂
    have : v' = v := by
      apply p.cart.1.hom_ext
      · refine (congrArg (v' ≫ ·) hφ'.symm).trans (Eq.trans ?_ (congrArg (v ≫ ·) hφ))
        show v' ≫ u'.cm.F ≫ m'.φ = v ≫ u.cm.F ≫ d.m.φ
        rw [← Category.assoc, ← Category.assoc, a₁, b₁]
        exact (hu' τ i).trans (hu τ i).symm
      · exact b₂.trans a₂.symm
    rw [← a₁, ← b₁, this, Category.assoc]
    exact congrArg (v ≫ ·) hmv
  · obtain ⟨w, gw₁, rw₁, cw₁⟩ := ν.lin
    have cond : (fst (Over.mk y₂.x) d.Xo₂.univ.t.G).left ≫ y₂.x =
        (snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left ≫ d.Xo₂.univ.t.G.hom := pullback.condition
    obtain ⟨q, q₁, q₂⟩ : ∃ q : Gx y₂.x ⟶ Gx y₂'.x,
        q ≫ (fst (Over.mk y₂'.x) d.Xo₂.univ.t.G).left = (fst (Over.mk y₂.x) d.Xo₂.univ.t.G).left ∧
        q ≫ (snd (Over.mk y₂'.x) d.Xo₂.univ.t.G).left = (snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left ≫ ν.φ :=
      ⟨pullback.lift (fst (Over.mk y₂.x) d.Xo₂.univ.t.G).left ((snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left ≫ ν.φ) (by
        show _ ≫ y₂'.x = _
        rw [hy, ← Category.assoc, cond, Category.assoc, Category.assoc, ν.cart.1.w]),
        pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    obtain ⟨f, hf⟩ : ∃ f : Gx y₂.x ⟶ o.t.G.left, f ≫ u.φ = (snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left :=
      ⟨_, u.cart.1.lift_fst _ _ cond.symm⟩
    have hφ₂ : u.φ ≫ d.m.φ = (u.φ ≫ ν.φ) ≫ m'.φ := by rw [← hmv, hφ, hφ']
    have hsn : (snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left ≫ d.m.φ =
        ((snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left ≫ ν.φ) ≫ m'.φ := by
      rw [← hf, Category.assoc, hφ₂]; simp only [Category.assoc]
    have hq : q ≫ pm' = pm := by
      apply pullback.hom_ext
      · exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) pb').trans (q₁.trans pb.symm))
      · refine (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) pa').trans (Eq.trans ?_ pa.symm))
        show q ≫ _ ≫ m'.φ = _
        rw [← Category.assoc, q₂, hsn]
    refine ⟨q, w, q₁, q₂, ⟨gw₁, rw₁, cw₁⟩, fun i' i W _ h₀ h₁ h₂ => fn_ext fun z hz => ?_⟩
    have hi' : ν.φ ((snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left z) ∈ d.Xo₂.univ.t.PP.L.U i' := mem_pull.1 (h₀ hz).1
    have hi : (snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left z ∈ d.Xo₂.univ.t.PP.L.U i := (h₀ hz).2
    obtain ⟨j, hj₁⟩ := exists_chart Xo.univ.t.PP.isLB (d.m.φ ((snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left z))
    have pf : u.φ (f z) = (snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left z := congrArg (fun g => g z) hf
    have pq : (snd (Over.mk y₂'.x) d.Xo₂.univ.t.G).left (q z) = ν.φ ((snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left z) :=
      congrArg (fun g => g z) q₂
    have ps : d.m.φ ((snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left z) =
        m'.φ (ν.φ ((snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left z)) := congrArg (fun g => g z) hsn
    have T := gw_triangle (hL.globalFns _ _ (ObjDim.isAbelianScheme o)).2 d.m m' ν u hφ₂
      (hx.trans (hx'.symm.trans (congrArg (· ≫ r') hy))) (rigIso_of d.m g₀ ρ₀) (rigIso_of m' g₀' ρ₀')
      (rigIso_of ν gw₁ rw₁) f z j i' i (by rw [pf]; exact hj₁) (by rw [pf]; exact hi') (by rw [pf]; exact hi)
    have A := gs_of_secMaps w₀ pa y.s y₂.s t sm ht (𝟙 _) z j i hj₁ hi
    have B := gs_of_secMaps (F := m'.φ) w₀' pa' y.s y₂'.s t' sm' ht' q z j i' (by rw [pq, ← ps]; exact hj₁)
      (by rw [pq]; exact hi')
    rw [hf] at T
    rw [Category.id_comp, Category.id_comp, T] at A
    rw [hq, q₂, A, Units.val_mul, _root_.mul_assoc] at B
    have C := (Units.mul_right_inj _).1 B
    refine (gs_appLE q _ W h₁ (𝟙 _) z hz _).trans (Eq.trans ?_ (gs_mul _ z W hz _ _).symm)
    rw [Category.id_comp]
    refine C.symm.trans (congrArg₂ (· * ·) ?_ (gs_res _ z h₂ hz _).symm)
    refine Eq.trans ?_ (gs_appLE _ _ W h₀ (𝟙 _) z hz _).symm
    rw [Category.id_comp]
    exact (gs_unit (snd (Over.mk y₂.x) d.Xo₂.univ.t.G).left z _ (h₀ hz) _).symm
end GlobalTheory
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.LevelCover
namespace GlobalTheory.LevCover
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l l₂ : Level H}
theorem levelMap_over_field_noetherian (hL : Out.Laws)
    (Xo : Moduli D l) (Xo₂ : Moduli D l₂) (hpq : 1 ≤ D.p + D.q) (hd : l.Dvd l₂) (r : Xo₂.X ⟶ Xo.X)
    (m : SABMap Xo₂.univ.t Xo.univ.t r)
    (hm₁ : ∀ a, (Xo₂.univ.eta a ^ (l₂.M / l.M)).left ≫ m.φ = r ≫ (Xo.univ.eta a).left)
    (hm₂ : ∀ a, (Xo₂.univ.etaA a ^ (l₂.A / l.A)).left ≫ m.φ = r ≫ (Xo.univ.etaA a).left)
    (F : Type) [Field F] (b : Base l F) (b₂ : Base l₂ F) (j : KA l →+* F) (j₂ : KA l₂ →+* F)
    (e₁ : j (baseKA l).ρ = b.ρ) (e₂ : j (baseKA l).ζ = b.ζ) (e₃ : j₂ (baseKA l₂).ρ = b₂.ρ)
    (e₄ : j₂ (baseKA l₂).ζ = b₂.ζ) (hρ : b.ρ = b₂.ρ) (hζ : b.ζ = b₂.ζ ^ (l₂.A / l.A))
    (rF : pullback Xo₂.s (spMap j₂) ⟶ pullback Xo.s (spMap j))
    (h₁ : rF ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r) (h₂ : rF ≫ pullback.snd _ _ = pullback.snd _ _) :
    IsFinite rF ∧ Etale rF ∧ Surjective rF := by
  have hsm0 : Smooth Xo.s := by
    have := Xo.smooth
    exact SmoothOfRelativeDimension.smooth D.dim Xo.s
  have hsm0₂ : Smooth Xo₂.s := by
    have := Xo₂.smooth
    exact SmoothOfRelativeDimension.smooth D.dim Xo₂.s
  have hsmX : Smooth (pullback.snd Xo.s (spMap j)) := inferInstance
  have hsmX₂ : Smooth (pullback.snd Xo₂.s (spMap j₂)) := inferInstance
  obtain ⟨rX, -, nX⟩ := isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field F _ _ hsmX
  obtain ⟨rX₂, -, -⟩ := isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field F _ _ hsmX₂

  obtain ⟨o, ⟨no⟩⟩ := obj_pull E H D l (KA l) F (baseKA l) b j Xo.X (pullback Xo.s (spMap j)) Xo.s
    (pullback.snd _ _) (pullback.fst _ _) e₁ e₂ pullback.condition Xo.univ
  obtain ⟨o₂, ⟨no₂⟩⟩ := obj_pull E H D l₂ (KA l₂) F (baseKA l₂) b₂ j₂ Xo₂.X (pullback Xo₂.s (spMap j₂)) Xo₂.s
    (rF ≫ pullback.snd _ _) (pullback.fst _ _) e₃ e₄ (by rw [h₂]; exact pullback.condition) Xo₂.univ
  have hno1 : ∀ a, (o.eta a).left ≫ no.toSABMap.φ = pullback.fst _ _ ≫ (Xo.univ.eta a).left := no.2
  have hno2 : ∀ a, (o.etaA a).left ≫ no.toSABMap.φ = pullback.fst _ _ ≫ (Xo.univ.etaA a).left := no.3
  have hno₂1 : ∀ a, (o₂.eta a).left ≫ no₂.toSABMap.φ = pullback.fst _ _ ≫ (Xo₂.univ.eta a).left := no₂.2
  have hno₂2 : ∀ a, (o₂.etaA a).left ≫ no₂.toSABMap.φ = pullback.fst _ _ ≫ (Xo₂.univ.etaA a).left := no₂.3
  have hRX : Represents o := represents_pullback ObjMaps.id_comp_cancel Xo j
    (fun S s o' hS => moduli_rep_of_base ObjMaps.id_comp_cancel E H D l Xo F b j S s o' hS e₁ e₂) rfl o no
  have hRX₂ : Represents o₂ := represents_pullback ObjMaps.id_comp_cancel Xo₂ j₂
    (fun S s o' hS => moduli_rep_of_base ObjMaps.id_comp_cancel E H D l₂ Xo₂ F b₂ j₂ S s o' hS e₃ e₄) h₂ o₂ no₂

  obtain ⟨Y, π, oc, mc, hπf, hπe, hπs, hmc, huniv⟩ :=
    levelCover_noetherian hL E H D l l₂ F b b₂ _ (pullback.snd Xo.s (spMap j)) o nX hpq hd hρ hζ
  have hsmπ : Smooth π := inferInstance
  have hsmY : Smooth (π ≫ pullback.snd Xo.s (spMap j)) := inferInstance
  obtain ⟨rY, -, -⟩ := isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field F _ _ hsmY
  obtain ⟨o₁, ⟨n₁⟩⟩ := obj_pull E H D l F F b b (RingHom.id F) _ Y (pullback.snd _ _) (π ≫ pullback.snd _ _) π
    rfl rfl (by rw [spMap_id', Category.comp_id]) o

  obtain ⟨mcomp, hmcomp⟩ := sab_comp no₂.toSABMap m h₁.symm
  obtain ⟨m₂, hm₂'⟩ := sab_cancel no.toSABMap mcomp rF rfl
  have hm₂c : (∀ a, (o₂.eta a ^ (l₂.M / l.M)).left ≫ m₂.φ = rF ≫ (o.eta a).left) ∧
      (∀ a, (o₂.etaA a ^ (l₂.A / l.A)).left ≫ m₂.φ = rF ≫ (o.etaA a).left) := by
    constructor
    · intro a
      apply sec_cancel m₂ no.toSABMap
      rw [hm₂', hmcomp, ← Category.assoc, sec_pow _ _ _ (hno₂1 a), Category.assoc, hm₁ a, ← Category.assoc,
        ← h₁, Category.assoc, hno1 a]
    · intro a
      apply sec_cancel m₂ no.toSABMap
      rw [hm₂', hmcomp, ← Category.assoc, sec_pow _ _ _ (hno₂2 a), Category.assoc, hm₂ a, ← Category.assoc,
        ← h₁, Category.assoc, hno2 a]
  obtain ⟨h, hiso, hπ⟩ := iso_cover ObjMaps.id_comp_cancel (l₂.M / l.M) (l₂.A / l.A) o o₂ oc o₁ n₁ m₂ mc hm₂c hmc
    hRX hRX₂ rX₂ rY (obj_rigid_closed hL E H D l F F b b _ Y (pullback.snd _ _) (π ≫ pullback.snd _ _) o o₁ π
      (Or.inl rY)) huniv
  rw [← hπ]
  exact ⟨inferInstance, inferInstance, inferInstance⟩
end
end GlobalTheory.LevCover
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.LevelCover
namespace GlobalTheory.LevCover
theorem levelMap_finite_etale_surjective_of_laws (hL : Out.Laws) : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l l₂ : Level H) (Xo : Moduli D l) (Xo₂ : Moduli D l₂), 1 ≤ D.p + D.q → l.Dvd l₂ → ∀ (r : Xo₂.X ⟶ Xo.X) (jK : KA l →+* KA l₂) (m : SABMap Xo₂.univ.t Xo.univ.t r), (∀ x, ((jK x : KA l₂) : ℂ) = ((x : KA l) : ℂ)) ∧ r ≫ Xo.s = Xo₂.s ≫ spMap jK ∧ (∀ a, (Xo₂.univ.eta a ^ (l₂.M / l.M)).left ≫ m.φ = r ≫ (Xo.univ.eta a).left) ∧ (∀ a, (Xo₂.univ.etaA a ^ (l₂.A / l.A)).left ≫ m.φ = r ≫ (Xo.univ.etaA a).left) → ∀ (c : Coeff l) (c₂ : Coeff l₂) (hc : c.F = c₂.F) (rF : Xo₂.XF c₂ ⟶ Xo.XF c), rF ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r → rF ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap (IntermediateField.inclusion hc.le).toRingHom → IsFinite rF ∧ Etale rF ∧ Surjective rF := by
  intro E _ _ _ H D l l₂ Xo Xo₂ hpq hd r jK m hr c c₂ hc rF h₁ h₂
  obtain ⟨-, -, hm₁, hm₂⟩ := hr
  obtain ⟨F, fin, conj, zm, le⟩ := c
  obtain ⟨F₂, fin₂, conj₂, zm₂, le₂⟩ := c₂
  dsimp only at hc
  subst hc
  rw [spMap_inclusion_self, Category.comp_id] at h₂
  exact levelMap_over_field_noetherian hL Xo Xo₂ hpq hd r m hm₁ hm₂ F (baseOf l F le) (baseOf l₂ F le₂)
    (IntermediateField.inclusion le).toRingHom (IntermediateField.inclusion le₂).toRingHom rfl rfl rfl rfl
    (baseOf_rho l l₂ F le le₂) (baseOf_zeta l l₂ F le le₂ hd.2.2) rF h₁ h₂
end GlobalTheory.LevCover
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory
theorem levelMaps_closed : Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), 1 ≤ D.p + D.q → ToroidalLevelCompatibility (H := H) (D := D) := by
  intro hL

  have hsm := isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field
  have hid := ObjMaps.id_comp_cancel
  have hlow := obj_lower_level
  have hrep := moduli_rep_of_base hid
  have hsim := SimAlg.sim_group
  have hact := Moduli.LevelAction.similitude_acts hsm hid hlow hrep
    (exists_obj_twist_by_similitude hsim) hsim
  exact levelMaps_of_parts (exists_levelMap hsm hid hlow hrep) hact
    (LevCover.levelMap_finite_etale_surjective_of_laws hL)
    (levelMap_fibre_orbit hL obj_pull hid obj_isAbelianScheme_dim_rigidified_sym hlow
      (obj_rigid_closed hL) hrep tateIso_differ_by_similitude hsim hact)
end GlobalTheory
end
section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LevPull
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LevOrbit
theorem fibre_torsor : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (d : DeltaDat Xo c 0), 1 ≤ Dw.p + Dw.q → d.IsLev → d.l₂.A = 1 → (∀ h : KA l ≤ KA d.l₂, d.r ≫ Xo.s = d.Xo₂.s ≫ ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap (IntermediateField.inclusion h).toRingHom) → ∀ (lift : Gam Dw d.l₂ → Dw.La →ₗ[𝓞 E] Dw.La), IsLift lift → ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] [Algebra d.c₂.F k], (∀ a : c.F, algebraMap d.c₂.F k (d.eF a) = algebraMap c.F k a) → ∀ (y₂ y₂' : FrPt d.Xo₂ d.c₂ k) (y : FrPt Xo c k), FrOver d y₂ y → (FrOver d y₂' y ↔ ∃ γ, CongMod l.Mb (lift γ) LinearMap.id ∧ levR (lift γ, LinearMap.id) y₂ y₂') ∧ ∀ γ γ', levR (lift γ, LinearMap.id) y₂ y₂' → levR (lift γ', LinearMap.id) y₂ y₂' → γ = γ' := by
  intro E _ _ _ H Dw l Xo c d hpq hlev hA hbase lift hlift k _ _ _ _ hk y₂ y₂' y hy
  obtain ⟨hd, hM, -, -, -, hE, -, -, -⟩ := id hlev
  have hLaws : ReciprocityTheory.ChartRestriction.G.Out.Laws := GlobalTheory.T.abelianScheme_laws_unconditional.1
  have hN := GlobalTheory.levelMaps_closed hLaws E H Dw hpq
  refine ⟨⟨fun h' => ?_, fun ⟨γ, hγ, hr⟩ => ?_⟩, fun γ γ' h₁ h₂ => GlobalTheory.T.levelStructureChange_framedGeometricPoint_unique E H Dw d.l₂ d.Xo₂ d.c₂ hpq hA lift hlift k y₂ y₂' γ γ' h₁ h₂⟩
  · obtain ⟨g, ρ, ν, hg, -, hmv, hfr⟩ :=
      GlobalTheory.exists_levMove_of_frOver hLaws E H Dw l Xo c 0 d hN hd hM hE d.r d.m hE k hk y y₂ y₂' hy h'
    obtain ⟨γ, hγ⟩ := exists_gam_of_sim d.l₂ g
    have hl : ∀ a, lift γ a - g.f d.l₂.M a ∈ d.l₂.Mb • (⊤ : Submodule (𝓞 E) Dw.La) := fun a => by
      have e := congrArg (fun f => f a) (hlift γ)
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, LinearEquiv.coe_coe, hγ] at e
      exact (Submodule.Quotient.eq _).1 e
    refine ⟨γ, fun a => ?_, (GlobalTheory.LevelActionOfLifts.levR_congr hl y₂ y₂').2 ⟨ρ.hom, ν, inferInstance,
      ⟨hmv.1, hmv.2.1, fun a => ?_⟩, hfr⟩⟩
    · have h1 : lift γ a - g.f d.l₂.M a ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La) :=
        Submodule.smul_mono_left hd.2.1 (hl a)
      have h2 := GlobalTheory.LevelFibre.sub_mem_of_inGam hd hg a
      have := Submodule.add_mem _ h1 h2
      rwa [sub_add_sub_cancel] at this
    · have e : ∀ x x', d.Xo₂.univ.etaA x = d.Xo₂.univ.etaA x' := fun x x' => by
        have h1 := d.Xo₂.univ.etaA_ker x
        have h2 := d.Xo₂.univ.etaA_ker x'
        rw [hA, one_smul] at h1 h2
        rw [h1, h2]
      rw [e (LinearMap.id a) (g.f d.l₂.A a)]
      exact hmv.2.2 a
  · obtain ⟨ρ₂, ν₂, hi, hmv, hfr⟩ := hr
    obtain ⟨e₁, e₂⟩ := GlobalTheory.T.levMove_comp_r_eq_of_trivial_mod E H Dw l Xo c 0 d hpq hlev hA hbase ρ₂ ν₂ (lift γ) LinearMap.id hi hmv hγ
    obtain ⟨⟨ι, hι, hone⟩, -, -⟩ := GlobalTheory.T.framedPointMove_calculus E H Dw l Xo c
    exact GlobalTheory.frOver_of_square_of_frMove E H Dw l Xo c 0 d (𝟙 _) ι ρ₂ ν₂ d.r d.m (by rw [e₁, Category.comp_id])
      (by rw [e₂, hι, Category.comp_id]) k y y y₂ y₂' hy (hone k y) hfr
end GlobalTheory.LevOrbit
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
open CategoryTheory NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) (d : DeltaDat Xo c 0), 1 ≤ Dw.p + Dw.q → d.IsLev → d.l₂.A = 1 → (∀ h : KA l ≤ KA d.l₂, d.r ≫ Xo.s = d.Xo₂.s ≫ ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap (IntermediateField.inclusion h).toRingHom) → ∀ (lift : Gam Dw d.l₂ → Dw.La →ₗ[𝓞 E] Dw.La), IsLift lift → ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] [Algebra d.c₂.F k], (∀ a : c.F, algebraMap d.c₂.F k (d.eF a) = algebraMap c.F k a) → ∀ (y₂ y₂' : FrPt d.Xo₂ d.c₂ k) (y : FrPt Xo c k), FrOver d y₂ y → (FrOver d y₂' y ↔ ∃ γ, CongMod l.Mb (lift γ) LinearMap.id ∧ levR (lift γ, LinearMap.id) y₂ y₂') ∧ ∀ γ γ', levR (lift γ, LinearMap.id) y₂ y₂' → levR (lift γ', LinearMap.id) y₂ y₂' → γ = γ' := by
  first | exact @GlobalTheory.LevOrbit.fibre_torsor | exact GlobalTheory.LevOrbit.fibre_torsor | (intros; apply GlobalTheory.LevOrbit.fibre_torsor <;> assumption)
