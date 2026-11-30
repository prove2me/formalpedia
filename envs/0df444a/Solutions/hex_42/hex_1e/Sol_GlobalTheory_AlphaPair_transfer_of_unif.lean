-- Prove2me | solution 1 for GlobalTheory.AlphaPair.transfer_of_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:36:14.535222+00:00
-- url     : https://prove2.me/submissions/4647e39f-e907-41e5-aa9d-34e921148330

import Mathlib
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubNRatioTwist
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AbelianPartProjectionRespectsOrthogonality
import Theorems.hex_a8.hex_80.Thm_GlobalTheory_AlphaPair_IsAlpha_map
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_11.hex_19.Thm_GlobalTheory_TorusInvariance_cube_val
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_b0.hex_a4.Thm_GlobalTheory_UU_cubN_ratio_twist
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_UU_cub_alg
import Theorems.hex_44.hex_0d.Thm_GlobalTheory_UU_toBase_mul_pullback
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_11.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_hom_ext_triple
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair
set_option maxHeartbeats 800000
namespace GlobalTheory.AlphaPair
theorem _root_.solution : ∀ (W : Type) [CommRing W] [IsDomain W] (I : Ideal W) (D : Out.DegData W I) (Av : Out.PolAV (Spec (CommRingCat.of (FractionRing W)))) (G : Over (Sp W)) [GrpObj G] [IsCommMonObj G] (U : Out.UnifPre I D Av G) (Ω : Type) [Field Ω] (β : W →+* Ω), (∀ a ∈ I, β a = 0) → ∀ τ : PtHom (spMap β) (spMap β) G D.toPre.P.A, (∀ (A : Type) [CommRing A] [Algebra Ω A] (x : overAt (spMap β) A ⟶ G) (x₀ : Sp A ⟶ (Out.thickObj W I 0 G).left), x₀ ≫ (Out.fstG I 0 G).left = x.left → (τ A x).left = x₀ ≫ (U.gt 0).pG.left) → ∀ n : ℕ, Transfer n U.cubG D.toPre.cub τ := by
  intro W _ _ I D Av G _ _ U Ω _ β hβ τ hτ n A _ _ x y h
  let β₀ : W ⧸ I ^ (0 + 1) →+* A := Ideal.Quotient.lift _ ((algebraMap Ω A).comp β) fun a ha => by
    rw [zero_add, pow_one] at ha
    rw [RingHom.comp_apply, hβ a ha, map_zero]
  let T₀ : Over (Spec (CommRingCat.of (W ⧸ I ^ (0 + 1)))) := Over.mk (spMap β₀)
  have hT : T₀.hom ≫ Out.thick W I 0 = (overAt (spMap β) A).hom := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  let ρ : overAt (spMap β) A ⟶ Over.mk (T₀.hom ≫ Out.thick W I 0) :=
    Over.homMk (𝟙 (Sp A)) ((Category.id_comp _).trans hT)
  let φ : (T₀ ⟶ Out.thickObj W I 0 G) →* (overAt (spMap β) A ⟶ G) :=
    (preHom ρ).comp (UU.toBaseHom (UU.toBase_mul_pullback G (Out.thick W I 0)) T₀)
  have hφ : ∀ r, (φ r).left = r.left ≫ (Out.fstG I 0 G).left := fun r => Category.id_comp _
  have hψ : ∀ r, (τ A (φ r)).left = r.left ≫ (U.gt 0).pG.left := fun r => hτ A _ _ (hφ r).symm
  have inj : Function.Injective φ := fun r s e => Over.OverMorphism.ext (pullback.hom_ext
    ((hφ r).symm.trans ((congrArg (·.left) e).trans (hφ s))) ((Over.w r).trans (Over.w s).symm))
  have surj : Function.Surjective φ := fun v =>
    ⟨Over.homMk (pullback.lift v.left T₀.hom ((Over.w v).trans hT.symm)) (pullback.lift_snd _ _ _),
      Over.OverMorphism.ext ((hφ _).trans (pullback.lift_fst _ _ _))⟩
  obtain ⟨x, rfl⟩ := surj x
  obtain ⟨y, rfl⟩ := surj y
  have hx : x ^ n = 1 := inj ((map_pow φ x n).trans (h.1.trans (map_one φ).symm))
  have hy : y ^ n = 1 := inj ((map_pow φ y n).trans (h.2.1.trans (map_one φ).symm))
  refine ⟨by rw [← map_pow, h.1, map_one], by rw [← map_pow, h.2.1, map_one], fun z J hJ => ?_⟩
  obtain ⟨N, hN⟩ := UU.exists_good_pt U.LG.isLB (Z := Sp A) z
  have key : ∀ a b d : T₀ ⟶ Out.thickObj W I 0 G,
      cubV D.toPre.cub z J (τ A (φ a)) (τ A (φ b)) (τ A (φ d)) *
        TorusInvariance.wVal U 0 z J N (a * b).left * TorusInvariance.wVal U 0 z J N (a * d).left *
        TorusInvariance.wVal U 0 z J N (b * d).left * TorusInvariance.wVal U 0 z J N (1 : T₀ ⟶ _).left =
      TorusInvariance.wVal U 0 z J N (a * b * d).left * TorusInvariance.wVal U 0 z J N a.left *
        TorusInvariance.wVal U 0 z J N b.left * TorusInvariance.wVal U 0 z J N d.left *
        cubV U.cubG z N (φ a) (φ b) (φ d) := by
    intro a b d
    have e := TorusInvariance.cube_val U (T := T₀) ![a, b, d] hJ hN
    have t₁ : WCub.tri (Out.thick W I 0) (U.gt 0).pG ![a, b, d] =
        (lift (τ A (φ a)) (lift (τ A (φ b)) (τ A (φ d)))).left := hom_ext_triple _ fun i => by
      rw [← Over.comp_left, ← Over.comp_left]
      fin_cases i <;> simp only [x3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, lift_fst,
        lift_snd_assoc, lift_snd, hψ] <;> rfl
    have t₂ : WCub.tri (Out.thick W I 0) (Out.fstG I 0 G) ![a, b, d] =
        (lift (φ a) (lift (φ b) (φ d))).left := hom_ext_triple _ fun i => by
      rw [← Over.comp_left, ← Over.comp_left]
      fin_cases i <;> simp only [x3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, lift_fst,
        lift_snd_assoc, lift_snd, hφ] <;> rfl
    have p : ∀ k : thK.{0}, (psum (Out.thickObj W I 0 G) ![a, b, d] k.down).left =
        (lift a (lift b d)).left ≫ thφ _ (x3 (Out.thickObj W I 0 G)) k := fun k =>
      congrArg (·.left) ((congrArg (fun q => psum _ q k.down) (funext fun i => by
        fin_cases i <;> simp [x3, preHom])).trans
        (psum_hom (preHom (lift a (lift b d))) (x3 (Out.thickObj W I 0 G)) k.down).symm)
    rw [t₁, t₂] at e
    simp only [p] at e
    exact UU.cub_alg (e.trans (congrArg₂ (· * ·) (prod_cub a b d (TorusInvariance.wVal U 0 z J N)) rfl))
  refine UU.cubN_ratio_twist ((τ A).comp φ) (fun r => TorusInvariance.wVal U 0 z J N r.left)
    (θ := cubV D.toPre.cub z J) (θ' := fun a b d => cubV U.cubG z N (φ a) (φ b) (φ d)) key hx hy ?_
  simpa only [cubN, map_mul, map_pow, map_one] using h.2.2 z N hN
end GlobalTheory.AlphaPair
