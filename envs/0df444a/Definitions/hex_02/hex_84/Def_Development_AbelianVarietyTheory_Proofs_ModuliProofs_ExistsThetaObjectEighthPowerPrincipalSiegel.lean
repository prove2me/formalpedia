-- Prove2me | Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectEighthPowerPrincipalSiegel
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectEighthPowerPrincipalSiegel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:03:33.289623+00:00
-- url     : https://prove2.me/theorems/028458ee-1b56-57d7-ac9a-56ee92a1df57
-- title:
--   Exists Theta Object Eighth Power Principal Siegel
-- statement:
--   Definitions and structural lemmas for Exists Theta Object Eighth Power Principal Siegel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsThetaObjectEighthPowerPrincipalSiegel.lean

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_2c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxesStatement
import Definitions.hex_38.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDefStatement
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_04.hex_c0.Thm_GlobalTheory_CechPic_cls_dual
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_22.hex_fb.Thm_GlobalTheory_CechPic_cls_tens
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_71.hex_16.Thm_GlobalTheory_CommPairing_commIsOf_iff
import Theorems.hex_cd.hex_72.Thm_GlobalTheory_CommutatorPairing_commIsOf_iff
import Theorems.hex_d8.hex_de.Thm_GlobalTheory_DescendedPrincipal_weilIs_mul_div
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_64.hex_6c.Thm_GlobalTheory_WeilIsogeny_weilIs_of_local
import Theorems.hex_84.hex_20.Thm_GlobalTheory_WeilIsogeny_weilIs_pull_hom
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.SiegelPower
open GlobalTheory.CechPic GlobalTheory.CommutatorPairing
section Pairing
variable {S : Scheme.{0}} {G A : Over S} [GrpObj G] [GrpObj A]
theorem exists_gen_dual {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ε : K → ℤ)
    (t : LB.Gen (LB.LinComb L φ ε)) (ht : t.IsGen) : ∃ u : LB.Gen (LB.LinComb (dual L) φ ε), u.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J : (Z ⟶ X) → L.ι), val (L := dual L) u r z J = (val t r z J)⁻¹ := by
  have hg : ∀ i j : K → L.ι, (LB.LinComb (dual L) φ ε).g i j = ((LB.LinComb L φ ε).g i j)⁻¹ := fun i j => by
    show ∏ k, res (le_inf (inf_le_left.trans (LB.wchart_le L φ i k)) (inf_le_right.trans (LB.wchart_le L φ j k)) :
        LB.wchart L φ i ⊓ LB.wchart L φ j ≤ φ k ⁻¹ᵁ (L.U (i k) ⊓ L.U (j k)))
        (pullU (φ k) (L.U (i k) ⊓ L.U (j k)) (L.g (i k) (j k))⁻¹) ^ ε k =
      (∏ k, res (le_inf (inf_le_left.trans (LB.wchart_le L φ i k)) (inf_le_right.trans (LB.wchart_le L φ j k)) :
        LB.wchart L φ i ⊓ LB.wchart L φ j ≤ φ k ⁻¹ᵁ (L.U (i k) ⊓ L.U (j k)))
        (pullU (φ k) (L.U (i k) ⊓ L.U (j k)) (L.g (i k) (j k))) ^ ε k)⁻¹
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have e : ∀ {U V : Y.Opens} (h : V ≤ U) (a : Γ(Y, U)ˣ) (n : ℤ), res h a⁻¹ ^ n = (res h a ^ n)⁻¹ := fun h a n => by
      rw [map_inv, inv_zpow]
    rw [map_inv (pullU _ _)]
    exact e _ _ _
  refine ⟨⟨fun j => (t.s j)⁻¹⟩, fun i j => ?_, fun Z r z J => map_inv _ _⟩
  have h := congrArg (·⁻¹) (ht i j)
  simp only [mul_inv, ← map_inv] at h
  exact h.trans (congrArg (· * _) (hg i j).symm)
theorem exists_theta_dual {L : LB G.left} {k : ℤ} {T : Over S} (θ : Out.ThetaGrp G L k T) :
    ∃ θ' : Out.ThetaGrp G (dual L) k T, θ'.pt = θ.pt ∧ ∀ (Z : Over S) (t : Z ⟶ T) (a : Z ⟶ G) (z : Z.left) (J),
      thetaVal θ' t a z J = (thetaVal θ t a z J)⁻¹ := by
  obtain ⟨u, hu, hv⟩ := exists_gen_dual (L := L) (K := Fin 2) ![(snd T G).left, (Out.translPt G θ.pt).left] ![k, -k]
    θ.φ θ.isGen
  exact ⟨⟨θ.pt, u, hu⟩, rfl, fun Z t a z J => hv _ _ z J⟩
theorem weilIs_dual (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme G) {L : LB G.left} (hL : L.IsLB) {n : ℤ} {T : Over S}
    {x y : T ⟶ G} {c : Γ(T.left, ⊤)ˣ} (h : Out.WeilIs G L n x y c) : Out.WeilIs G (dual L) n x y c⁻¹ := by
  refine WeilIsogeny.weilIs_of_local hG hA (isLB_dual hL) fun p => ?_
  obtain ⟨V, hV, ⟨θx, θy, ex, ey⟩, H⟩ := h p
  obtain ⟨θx', fx, vx⟩ := exists_theta_dual θx
  obtain ⟨θy', fy, vy⟩ := exists_theta_dual θy
  refine ⟨V, hV, θx', θy', fx.trans ex, fy.trans ey, (commIsOf_iff (isLB_dual hL) _ _ _).2 fun Z t a z J hJ => ?_⟩
  have e := (commIsOf_iff hL _ _ _).1 (H θx θy ex ey) Z t a z J hJ
  have e' : Out.unitRes V c⁻¹ = (Out.unitRes V c)⁻¹ := map_inv _ _
  rw [e', map_inv, ← e]
  unfold commVal
  rw [vx, vx, vy, vy, fx, fy]
  simp only [mul_inv]
theorem weilIs_of_cls (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme G) {L : LB G.left} (hL : L.IsLB) {M : LB A.left}
    (hM : M.IsLB) (ψ : G ⟶ A) [IsMonHom ψ] (e : cls L hL = pull ψ.left (cls M hM)) {n : ℤ} {T : Over S}
    {x y : T ⟶ G} {c : Γ(T.left, ⊤)ˣ} (h : Out.WeilIs A M n (x ≫ ψ) (y ≫ ψ) c) : Out.WeilIs G L n x y c := by
  have h₁ : (lbPow L 1).IsLB := LB.isLB_linComb hL _ _
  have := WeilIsogeny.weilIs_pull_hom hG hA hL hM ψ (d := 1)
    ((cls_eq_iff h₁ (pull_isLB hM _)).1 (by rw [cls_lbPow hL, one_smul, e]; rfl)) h
  simpa using this
def pairGroup (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme G) (n : ℤ) {T : Over S} (x y : T ⟶ G)
    {L₀ : LB G.left} (hL₀ : L₀.IsLB) {c₀ : Γ(T.left, ⊤)ˣ} (h₀ : Out.WeilIs G L₀ n x y c₀) :
    AddSubgroup (CechPic.Pic G.left × Additive Γ(T.left, ⊤)ˣ) :=
  have tr : ∀ {L L' : LB G.left} (hL : L.IsLB) (hL' : L'.IsLB) {c}, cls L hL = cls L' hL' →
      Out.WeilIs G L' n x y c → Out.WeilIs G L n x y c := fun hL hL' c e h =>
    weilIs_of_cls hG hA hL hL' (𝟙 G) (e.trans (pull_id _).symm) (by simpa using h)
  have add : ∀ {p q : CechPic.Pic G.left × Additive Γ(T.left, ⊤)ˣ},
      (∃ L hL, cls L hL = p.1 ∧ Out.WeilIs G L n x y p.2.toMul) →
      (∃ L hL, cls L hL = q.1 ∧ Out.WeilIs G L n x y q.2.toMul) →
      ∃ L hL, cls L hL = (p + q).1 ∧ Out.WeilIs G L n x y (p + q).2.toMul := by
    rintro p q ⟨L, hL, e, h⟩ ⟨M, hM, e', h'⟩
    have hN := isLB_tens hL hM
    refine ⟨_, hN, by rw [cls_tens hL hM, e, e']; rfl, DescendedPrincipal.weilIs_mul_div hG hA hN hL h
      (tr (LB.isLB_div hN hL) hM ?_ h')⟩
    rw [cls_div hN hL, cls_tens hL hM, add_sub_cancel_left]
  have neg : ∀ {p : CechPic.Pic G.left × Additive Γ(T.left, ⊤)ˣ},
      (∃ L hL, cls L hL = p.1 ∧ Out.WeilIs G L n x y p.2.toMul) →
      ∃ L hL, cls L hL = (-p).1 ∧ Out.WeilIs G L n x y (-p).2.toMul := by
    rintro p ⟨L, hL, e, h⟩
    exact ⟨_, isLB_dual hL, by rw [cls_dual hL, e]; rfl, weilIs_dual hG hA hL h⟩
  { carrier := {p | ∃ L hL, cls L hL = p.1 ∧ Out.WeilIs G L n x y p.2.toMul}
    add_mem' := add
    neg_mem' := neg
    zero_mem' := by
      have h : ∃ L hL, cls L hL = (cls L₀ hL₀, Additive.ofMul c₀).1 ∧
        Out.WeilIs G L n x y (cls L₀ hL₀, Additive.ofMul c₀).2.toMul := ⟨L₀, hL₀, rfl, h₀⟩
      have := add h (neg h)
      rwa [add_neg_cancel] at this }
end Pairing
end GlobalTheory.SiegelPower
namespace GlobalTheory.SiegelPower
open GlobalTheory.CechPic
section Algebra
variable {Γ M : Type*} [CommGroup Γ] [AddCommGroup M] {B : Γ → Γ → M}
  (hB : ∀ x x' y, B (x * x') y = B x y + B x' y) (hs : ∀ x y, B x y = B y x)
def quad (B : Γ → Γ → M) {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → Γ) : M :=
  ∑ uv : Fin n × Fin n, W uv.1 uv.2 • B (x uv.1) (x uv.2)
variable {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ)
end Algebra
end GlobalTheory.SiegelPower
namespace GlobalTheory.SiegelPower
open GlobalTheory.CechPic
section Geometry
variable {S : Scheme.{0}} {A G : Over S} [GrpObj A] [IsCommMonObj A] [GrpObj G] {Pb : LB (G2 A).left} (hP : Pb.IsLB)
def bi {T : Over S} (a b : T ⟶ A) : CechPic.Pic T.left := pull (lift a b).left (cls Pb hP)
abbrev sharp (Pb : LB (G2 A).left) {n : ℕ} (pr : Fin n → (G ⟶ A)) (W : Matrix (Fin n) (Fin n) ℤ) : LB G.left :=
  LB.LinComb Pb (K := Fin n × Fin n) (fun uv => (lift (pr uv.1) (pr uv.2)).left) (fun uv => W uv.1 uv.2)
variable {n : ℕ} (pr : Fin n → (G ⟶ A)) (W : Matrix (Fin n) (Fin n) ℤ)
variable (hpr : ∀ u, IsMonHom (pr u))
  (hB : ∀ (T : Over S) (x x' y : T ⟶ A), bi hP (x * x') y = bi hP x y + bi hP x' y)
  (hs : ∀ (T : Over S) (x y : T ⟶ A), bi hP x y = bi hP y x)
end Geometry
end GlobalTheory.SiegelPower
namespace GlobalTheory.SiegelPower
open GlobalTheory.CechPic
end GlobalTheory.SiegelPower
end


