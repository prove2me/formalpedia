-- Prove2me | solution 1 for GlobalTheory.WeilPhi.exists_hom_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:01:42.951711+00:00
-- url     : https://prove2.me/submissions/6b3e2a8e-cb04-4750-ad98-ccc4a2ad670a

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_6f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationTorsionTower
import Theorems.hex_ab.hex_8f.Thm_GlobalTheory_WeilPhi_ev_comp_left
import Theorems.hex_fd.hex_2c.Thm_GlobalTheory_WeilPhi_ev_comp_right
import Theorems.hex_5a.hex_a7.Thm_GlobalTheory_WeilPhi_exists_hom_dual
import Theorems.hex_fe.hex_c2.Thm_GlobalTheory_WeilPhi_weil_level_left
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_98.hex_1a.Thm_GlobalTheory_PDivGroup_TorsionTower_mulP_y
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_WeilIntegral_InOpen_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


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
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
open GlobalTheory GlobalTheory.WeilPhi
open scoped NNReal
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.WeilPhi
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] (Λ : Type) [CommRing Λ] [StarRing Λ] (P : Point p v O Λ), WeilIntegralFinite P → ∀ (G : PDivGroup p O) (tw : G.TorsionTower P.Gt), ∃ φ : G ⟶ G.dual, ∀ (s s' : G.Tate) (n : ℕ), algebraMap O C (muRoot (pairing G O s (tateMap G G.dual O φ s')) n) = (weil P.A (p ^ n) (P.toA (GlobalTheory.DeRham.spOver (s.pt n) ≫ tw.y n)) (P.toA (GlobalTheory.DeRham.spOver (s'.pt n) ≫ tw.y n)) : C) := by
  intro p _ C _ _ _ v O _ _ _ _ _ _ _ Λ _ _ P hW G tw
  have hi : Function.Injective (algebraMap O C) := P.integers.hom_inj
  haveI : IsIntegrallyClosedIn O C := isIntegrallyClosedIn_iff.2
    ⟨hi, fun hx => P.integers.exists_of_le_one (P.integers.mem_of_integral hx)⟩
  let q : ∀ n, WithConv (G.A n →ₐ[O] O) →* Pts P.A.A := fun n => P.toA.comp (tw.pts n O)
  have hq : ∀ n x, q n x ^ p ^ n = 1 := fun n x => by rw [← map_pow, G.pts_pow_self, map_one]
  have hp := one_le_ppow p
  have hu : ∀ n, ∃ u : G.A n ⊗[O] G.A n, ∀ y x : WithConv (G.A n →ₐ[O] O),
      algebraMap O C (ev y.ofConv x.ofConv u) = (weil P.A (p ^ n) (q n y) (q n x) : C) := fun n => by
    obtain ⟨u, hu⟩ := hW (G.A n ⊗[O] G.A n) (p ^ n) (hp n)
      (GlobalTheory.DeRham.spOver Algebra.TensorProduct.includeLeft ≫ tw.y n)
      (GlobalTheory.DeRham.spOver Algebra.TensorProduct.includeRight ≫ tw.y n)
      ((tw.exists_iff n _).1 ⟨_, rfl⟩) ((tw.exists_iff n _).1 ⟨_, rfl⟩)
    refine ⟨u, fun y x => (hu _).trans ?_⟩
    have e : ∀ (ψ : G.A n ⊗[O] G.A n →ₐ[O] O) (i : G.A n →ₐ[O] G.A n ⊗[O] G.A n),
        (Pdiv.ptMap ψ ≫ GlobalTheory.DeRham.spOver i ≫ tw.y n : specO O O ⟶ P.Gt) =
          GlobalTheory.DeRham.spOver (ψ.comp i) ≫ tw.y n := fun ψ i => by
      rw [← GlobalTheory.DeRham.spOver_comp, Category.assoc]
      rfl
    rw [e, e, ev_comp_left, ev_comp_right]
    rfl
  choose u hu using hu
  refine (exists_hom_dual C G u (fun n => ⟨fun x => hi ?_, fun x => hi ?_,
    fun y y' x => hi ?_, fun y y' x => hi ?_⟩) fun n y x => hi ?_).imp
      fun φ hφ s s' n => by rw [hφ]; exact hu n (s.conv n) (s'.conv n)
  · have := weil_pow_left (hp n) (hq n 1) (hq n (.toConv x)) 0
    rw [pow_zero, pow_zero] at this
    rw [hu n 1 (.toConv x), map_one, this, map_one, Units.val_one]
  · have := weil_pow_right (hp n) (hq n 1) (hq n (.toConv x)) 0
    rw [pow_zero, pow_zero] at this
    rw [hu n (.toConv x) 1, map_one, this, map_one, Units.val_one]
  · rw [map_mul, hu n _ (.toConv x), hu n _ (.toConv x), hu n _ (.toConv x), map_mul,
      weil_mul_left (hp n) (hq n _) (hq n _) (hq n _), Units.val_mul]
  · rw [map_mul, hu n (.toConv x), hu n (.toConv x), hu n (.toConv x), map_mul,
      weil_mul_right (hp n) (hq n _) (hq n _) (hq n _), Units.val_mul]
  · have h1 : q (n + 1) (.toConv (x.comp (G.res n : G.A (n + 1) →ₐ[O] G.A n))) = q n (.toConv x) := by
      refine congrArg P.toA ?_
      change GlobalTheory.DeRham.spOver (x.comp _) ≫ tw.y (n + 1) = GlobalTheory.DeRham.spOver x ≫ tw.y n
      rw [← GlobalTheory.DeRham.spOver_comp, Category.assoc, tw.res]
    have h2 : q n (.toConv (y.comp (G.mulP n : G.A n →ₐ[O] G.A (n + 1)))) =
        q (n + 1) (.toConv y) ^ p := by
      refine (congrArg P.toA ?_).trans (map_pow P.toA _ p)
      change GlobalTheory.DeRham.spOver (y.comp _) ≫ tw.y n = (GlobalTheory.DeRham.spOver y ≫ tw.y (n + 1)) ^ p
      rw [← GlobalTheory.DeRham.spOver_comp, Category.assoc, tw.mulP_y, MonObj.comp_pow]
    have a1 := hu (n + 1) (.toConv y) (.toConv (x.comp (G.res n : G.A (n + 1) →ₐ[O] G.A n)))
    have a2 := hu n (.toConv (y.comp (G.mulP n : G.A n →ₐ[O] G.A (n + 1)))) (.toConv x)
    rw [h1] at a1
    rw [h2] at a2
    refine a1.trans (Eq.trans ?_ a2.symm)
    exact congrArg Units.val
      (weil_level_left (hp n) (Fact.out : p.Prime).pos (hq n _) (hq (n + 1) _))
end GlobalTheory.WeilPhi
