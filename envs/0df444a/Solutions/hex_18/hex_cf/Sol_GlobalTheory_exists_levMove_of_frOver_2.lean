-- Prove2me | solution 2 for GlobalTheory.exists_levMove_of_frOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:40:45.551127+00:00
-- url     : https://prove2.me/submissions/3badca8c-516f-4ad7-be3a-47317565d942

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_fc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SabMapEqOfLevelEq
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
import Theorems.hex_8c.hex_36.Thm_GlobalTheory_OverMove_gs_of_secMaps
import Theorems.hex_b0.hex_61.Thm_GlobalTheory_OverMove_rigIso_of
import Theorems.hex_b0.hex_22.Thm_GlobalTheory_OverMove_gw_triangle
import Theorems.hex_02.hex_ec.Thm_GlobalTheory_OverMove_exists_fib
import Theorems.hex_c1.hex_95.Thm_GlobalTheory_OverMove_exists_objMap
import Theorems.hex_79.hex_5d.Thm_GlobalTheory_OverMove_fib_move
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_26.hex_f2.Thm_GlobalTheory_obj_pull
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_fb.hex_e7.Thm_P2M_GlobalTheory_LevelFibre_spMap_id__1667273981db
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open OverMove
namespace GlobalTheory
theorem _root_.solution : Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n), @ToroidalLevelCompatibility E _ _ _ H Dw → l.Dvd d.l₂ → d.l₂.M = l.M * d.pd → d.EtaOK → ∀ (r' : d.Xo₂.X ⟶ Xo.X) (m' : SABMap d.Xo₂.univ.t Xo.univ.t r'), DeltaDat.EtaOK { d with r := r', m := m' } → ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] [Algebra d.c₂.F k], (∀ a : c.F, algebraMap d.c₂.F k (d.eF a) = algebraMap c.F k a) → ∀ (y : FrPt Xo c k) (y₂ y₂' : FrPt d.Xo₂ d.c₂ k), FrOver d y₂ y → FrOver { d with r := r', m := m' } y₂' y → ∃ (g : Sim Dw) (ρ : d.Xo₂.X ≅ d.Xo₂.X) (ν : SABMap d.Xo₂.univ.t d.Xo₂.univ.t ρ.hom), g.InGam l d.l₂ ∧ d.Xo₂.LevAut g ρ ∧ IsLevMove ρ.hom ν (g.f d.l₂.M) (g.f d.l₂.A) ∧ FrMove ρ.hom ν y₂ y₂' := by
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
