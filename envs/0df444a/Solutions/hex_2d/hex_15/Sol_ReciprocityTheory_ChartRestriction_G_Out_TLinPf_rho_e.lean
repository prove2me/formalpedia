-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Out.TLinPf.rho_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:50:29.416153+00:00
-- url     : https://prove2.me/submissions/e332aeed-f732-47c1-b425-3b3d5aec26c8

import Definitions.hex_af.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_PairProp
import Definitions.hex_dd.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ResEqOfResEq
import Theorems.hex_fe.hex_e9.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_map_rfl__124873d90145
import Theorems.hex_2d.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_pullGen_s_val
import Theorems.hex_fe.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_appLE_one
import Theorems.hex_e8.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_appLE_res
import Theorems.hex_fc.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_corr_one_pull
import Theorems.hex_29.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_eSec_h
import Theorems.hex_77.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_eSec_lift
import Theorems.hex_a0.hex_6b.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_u_zero
import Theorems.hex_6d.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eq_local
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d8.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_idx_exists
import Theorems.hex_cb.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LBVal_mulGen_val
import Theorems.hex_89.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_Semi_TorusInj_appLE_of_eq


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.TLinPf
open Semi
open ZeroLinearity
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {O : Type} [Ring O] [StarRing O]
  {D : DegData R I} [Module O D.toPre.X] {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  (ιD : D.OAct O) (ιG : RingAct G O) (e : ℕ) (a : O) (χ : D.toPre.X)
  (hO : ∀ a : O, (Over.pullback (thick R I e)).map (ιG.act a) ≫ (U.gt e).q =
      (U.gt e).q ≫ (Over.pullback (thick R I e)).map (ιD.onB.act a))
  (u : LB.Gen (LB.LinComb D.toPre.P.L
    (rosatiφ D.toPre.P.A (ιD.onB.act (star a)) (ιD.onB.act a)) rosatiε))
include hO
namespace ReciprocityTheory.ChartRestriction.G.Out.TLinPf
theorem _root_.solution (hGF : GlobalFnsSt) (hu : u.IsGen)
    (hu0 : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ u (zero2 D.toPre.P.A))
      (LB.oneGen D.toPre.P.L))
    (ρ : Γ((thickObj R I e G).left, ⊤)ˣ) (hρ : PairProp U ιD ιG e a χ u ρ) :
    (eSec (thickObj R I e G)).appTop.hom ρ.val = 1 := by
  classical
  have hL := D.toPre.P.isLB
  have hz0 := u_zero ιD a u hGF hu hu0
  have F1 := eSec_h (I := I) ιG e a
  have F2 := eSec_lift U e χ
  let ε := eSec (thickObj R I e G)
  let cS := ((Over.map (thick R I e)).map η[thickObj R I e G] ≫ toUnit _ ≫ D.toPre.c χ).left
  let S' := (𝟙_ (Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))).left
  choose idx hidx using fun s : S' => idx_exists D.toPre.P.L hL s
  let jA : S' → Fin 4 ⊕ Fin 6 → D.toPre.P.L.ι := fun s k => idx s (ε ≫ φA U ιD e a χ k)
  let jB : S' → Fin 4 → D.toPre.P.L.ι := fun s k => idx s (ε ≫ φB U ιG e a χ k)
  let Us : S' → S'.Opens := fun s =>
    LB.wchart D.toPre.P.L (fun k => ε ≫ φB U ιG e a χ k) (jB s) ⊓
      LB.wchart D.toPre.P.L (fun k => ε ≫ φA U ιD e a χ k) (jA s)
  have hUs : ∀ s, s ∈ Us s := fun s =>
    ⟨Set.mem_iInter.2 fun k => hidx s _, Set.mem_iInter.2 fun k => hidx s _⟩
  have hcov : ⨆ s, Us s = ⊤ :=
    top_unique fun s _ => TopologicalSpace.Opens.mem_iSup.2 ⟨s, hUs s⟩
  have key : ∀ s, (ε.appLE ⊤ (Us s) (fun _ _ => trivial)).hom ρ.val = 1 := by
    intro s
    have cA : LB.Coh D.toPre.P.L (φA U ιD e a χ) (jA s) :=
      fun k1 k2 h => congrArg (idx s) (congrArg (ε ≫ ·) h)
    have cB : LB.Coh D.toPre.P.L (φB U ιG e a χ) (jB s) :=
      fun k1 k2 h => congrArg (idx s) (congrArg (ε ≫ ·) h)
    have cross : ∀ k k', φB U ιG e a χ k = φA U ιD e a χ k' → jB s k = jA s k' :=
      fun k k' h => congrArg (idx s) (congrArg (ε ≫ ·) h)
    have P := hρ (jA s) (jB s) cA cB cross
    have hU : Us s ≤ ε ⁻¹ᵁ (LB.wchart D.toPre.P.L (φB U ιG e a χ) (jB s) ⊓
        LB.wchart D.toPre.P.L (φA U ιD e a χ) (jA s)) :=
      fun x hx => ⟨LBVal.wchart_pull_le _ _ ε _ hx.1, LBVal.wchart_pull_le _ _ ε _ hx.2⟩
    have P2 := (congrArg (fun w => (ε.appLE _ (Us s) hU).hom (Units.val w)) P).trans
      (map_mul (ε.appLE _ (Us s) hU).hom _ _)
    have P' := (appLE_res ε _ hU _).symm.trans (P2.trans
      (congrArg₂ (· * ·) (appLE_res ε _ hU ρ) (appLE_res ε _ hU _)))

    have hB : Us s ≤ ε ⁻¹ᵁ LB.wchart D.toPre.P.L (φB U ιG e a χ) (jB s) :=
      fun x hx => LBVal.wchart_pull_le _ _ ε _ hx.1
    have hBO : ∀ k, ε ≫ φB U ιG e a χ k = ε ≫ D.toPre.Oφ (U.gt e).pG χ k := fun k => by
      show ε ≫ ((Over.pullback (thick R I e)).map (ιG.act a)).left ≫ _ = _
      rw [← Category.assoc, F1]
    have R1 : (ε.appLE _ (Us s) hB).hom ((rhs U ιG e a χ).s (jB s)).val = 1 := by
      refine (congrArg (ε.appLE _ (Us s) hB).hom (pullGen_s_val D.toPre.P.L _ _ (jB s))).trans ?_
      have cohB : LB.Coh D.toPre.P.L (fun k => ε ≫ D.toPre.Oφ (U.gt e).pG χ k) (jB s) :=
        fun k1 k2 h => congrArg (idx s) (((hBO k1).trans h).trans (hBO k2).symm)
      have hV : Us s ≤ LB.wchart D.toPre.P.L (fun k => ε ≫ D.toPre.Oφ (U.gt e).pG χ k) (jB s) :=
        fun x hx => Set.mem_iInter.2 fun k => by
          have := Set.mem_iInter.1 hx.1 k
          beta_reduce at this ⊢
          rwa [hBO k] at this
      have m : ((Over.pullback (thick R I e)).map (ιG.act a)).left.appLE _ _
          (LBVal.wchart_pull_le _ _ _ (jB s)) ≫ ε.appLE _ (Us s) hB =
          ε.appLE _ (Us s) (hV.trans (LBVal.wchart_pull_le _ _ ε (jB s))) := by
        rw [Scheme.Hom.appLE_comp_appLE]
        exact Semi.TorusInj.appLE_of_eq F1 _
      rw [← appLE_one D.toPre.P.L ((U.gt e).t χ) ε ((U.gt e).t_unit χ) (jB s) cohB (Us s) hV, ← m]
      rfl

    have hA : Us s ≤ ε ⁻¹ᵁ LB.wchart D.toPre.P.L (φA U ιD e a χ) (jA s) :=
      fun x hx => LBVal.wchart_pull_le _ _ ε _ hx.2
    have M := LBVal.mulGen_val D.toPre.P.L _ _ _ _ ((U.gt e).t (star a • χ))
      (LB.pullGen D.toPre.P.L _ _ u (lift (toUnit _ ≫ D.toPre.c χ) (U.gt e).pG).left) (jA s) _ le_rfl
    have L1 := (congrArg (ε.appLE _ (Us s) hA).hom ((map_rfl' _).symm.trans M)).trans
      (map_mul (ε.appLE _ (Us s) hA).hom _ _)

    have coh1 : LB.Coh D.toPre.P.L (fun k => ε ≫ D.toPre.Oφ (U.gt e).pG (star a • χ) k)
        (jA s ∘ Sum.inl) := fun k1 k2 h => congrArg (idx s) h
    have hV1 : Us s ≤ LB.wchart D.toPre.P.L (fun k => ε ≫ D.toPre.Oφ (U.gt e).pG (star a • χ) k)
        (jA s ∘ Sum.inl) := fun x hx => Set.mem_iInter.2 fun k => Set.mem_iInter.1 hx.2 (Sum.inl k)
    have T1 := appLE_one D.toPre.P.L ((U.gt e).t (star a • χ)) ε ((U.gt e).t_unit _) (jA s ∘ Sum.inl)
      coh1 (Us s) hV1
    have m1 := congrArg (fun ψ => ψ.hom (((U.gt e).t (star a • χ)).s (jA s ∘ Sum.inl)).val)
      (Scheme.Hom.map_appLE ε hA (homOfLE (fun x hx =>
        Set.mem_iInter.2 fun k => Set.mem_iInter.1 hx (Sum.inl k) :
          LB.wchart D.toPre.P.L (φA U ιD e a χ) (jA s) ≤ _)).op)

    have hF2k : ∀ k, ε ≫ φA U ιD e a χ (Sum.inr k) = cS ≫ ((zz D.toPre.P.A).left ≫
        rosatiφ D.toPre.P.A (ιD.onB.act (star a)) (ιD.onB.act a) k) := fun k => by
      show ε ≫ (lift (toUnit _ ≫ D.toPre.c χ) (U.gt e).pG).left ≫ _ = _
      rw [← Category.assoc, F2, Category.assoc]
    have coh2 : LB.Coh D.toPre.P.L (fun k => cS ≫ ((zz D.toPre.P.A).left ≫
        rosatiφ D.toPre.P.A (ιD.onB.act (star a)) (ιD.onB.act a) k)) (jA s ∘ Sum.inr) :=
      fun k1 k2 h => congrArg (idx s) (((hF2k k1).trans h).trans (hF2k k2).symm)
    have hV2' : Us s ≤ LB.wchart D.toPre.P.L (fun k => cS ≫ ((zz D.toPre.P.A).left ≫
        rosatiφ D.toPre.P.A (ιD.onB.act (star a)) (ιD.onB.act a) k)) (jA s ∘ Sum.inr) :=
      fun x hx => Set.mem_iInter.2 fun k => by
        have := Set.mem_iInter.1 hx.2 (Sum.inr k)
        beta_reduce at this ⊢
        rwa [hF2k k] at this
    have T2 := appLE_one D.toPre.P.L (LB.pullGen D.toPre.P.L _ _ u (zz D.toPre.P.A).left) cS
      (corr_one_pull D.toPre.P.L hz0 cS) (jA s ∘ Sum.inr) coh2 (Us s) hV2'
    have hW2 : Us s ≤ ε ⁻¹ᵁ LB.wchart D.toPre.P.L (fun k =>
        (lift (toUnit _ ≫ D.toPre.c χ) (U.gt e).pG).left ≫
          rosatiφ D.toPre.P.A (ιD.onB.act (star a)) (ιD.onB.act a) k) (jA s ∘ Sum.inr) :=
      fun x hx => LBVal.wchart_pull_le _ _ ε _ (Set.mem_iInter.2 fun k => Set.mem_iInter.1 hx.2 (Sum.inr k))
    have m2 : (lift (toUnit _ ≫ D.toPre.c χ) (U.gt e).pG).left.appLE _ _
        (LBVal.wchart_pull_le _ _ _ (jA s ∘ Sum.inr)) ≫ ε.appLE _ (Us s) hW2 =
        (zz D.toPre.P.A).left.appLE _ _ (LBVal.wchart_pull_le _ _ _ (jA s ∘ Sum.inr)) ≫
          cS.appLE _ (Us s) (hV2'.trans (LBVal.wchart_pull_le _ _ cS _)) := by
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact Semi.TorusInj.appLE_of_eq F2 _
    have V2 : (ε.appLE _ (Us s) hW2).hom ((LB.pullGen D.toPre.P.L _ _ u
        (lift (toUnit _ ≫ D.toPre.c χ) (U.gt e).pG).left).s (jA s ∘ Sum.inr)).val = 1 := by
      refine (congrArg (ε.appLE _ (Us s) hW2).hom (pullGen_s_val D.toPre.P.L _ _ _)).trans ?_
      refine (congrArg (fun ψ => ψ.hom (u.s (jA s ∘ Sum.inr)).val) m2).trans ?_
      refine Eq.trans ?_ T2
      exact congrArg (cS.appLE _ (Us s) _).hom (pullGen_s_val D.toPre.P.L _ _ _).symm
    have m3 := congrArg (fun ψ => ψ.hom ((LB.pullGen D.toPre.P.L _ _ u
        (lift (toUnit _ ≫ D.toPre.c χ) (U.gt e).pG).left).s (jA s ∘ Sum.inr)).val)
      (Scheme.Hom.map_appLE ε hA (homOfLE (fun x hx =>
        Set.mem_iInter.2 fun k => Set.mem_iInter.1 hx (Sum.inr k) :
          LB.wchart D.toPre.P.L (φA U ιD e a χ) (jA s) ≤ _)).op)
    have LHS1 : (ε.appLE _ (Us s) hA).hom ((lhs U ιD e a χ u).s (jA s)).val = 1 :=
      L1.trans ((congrArg₂ (· * ·) (m1.trans T1) (m3.trans V2)).trans (_root_.mul_one _))
    exact (_root_.mul_one _).symm.trans ((congrArg _ R1).symm.trans (P'.symm.trans LHS1))
  refine eq_local Us hcov _ _ fun s => ?_
  exact (key s).trans (map_one _).symm
end ReciprocityTheory.ChartRestriction.G.Out.TLinPf
