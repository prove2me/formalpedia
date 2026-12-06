-- Prove2me | solution 1 for GlobalTheory.PPAS.exists_isDualRiemann_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:08:09.405601+00:00
-- url     : https://prove2.me/submissions/35011713-d4c9-4bf7-ad85-39e8d0f51115

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_05.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDualRiemannOf
import Theorems.hex_8e.hex_7e.Thm_GlobalTheory_DualRiemannEx_form_dualGram_smul
import Theorems.hex_dc.hex_20.Thm_GlobalTheory_DualRiemannEx_form_dualGram_conj
import Theorems.hex_fa.hex_e3.Thm_GlobalTheory_DualRiemannEx_exists_isUnit
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_cf.hex_d2.Thm_GlobalTheory_Adelic_projSys_form_eq
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_bd.hex_19.Thm_GlobalTheory_Conormal_IsChart_d_surjective
import Theorems.hex_46.hex_b3.Thm_GlobalTheory_Conormal_exists_isChart
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_c7.hex_5e.Thm_GlobalTheory_LieVB_isVB_omega
import Theorems.hex_11.hex_d4.Thm_GlobalTheory_Met_IsConj_form_eq
import Theorems.hex_21.hex_d3.Thm_GlobalTheory_Met_form_eq
import Theorems.hex_82.hex_db.Thm_GlobalTheory_Met_form_frame
import Theorems.hex_70.hex_56.Thm_GlobalTheory_Met_form_resM
import Theorems.hex_94.hex_d0.Thm_GlobalTheory_PPAS_RiemannData_posDef
import Theorems.hex_86.hex_6a.Thm_GlobalTheory_PPAS_isVB_omega
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_26.hex_13.Thm_GlobalTheory_Vert_VertDiv_Extends_smul
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_b9.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_self
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory.Twist (resM)
open GlobalTheory.LieVB (omega unitSec dUnit)
open scoped ComplexOrder
open GlobalTheory
open GlobalTheory.DualRiemannEx
namespace GlobalTheory
namespace PPAS
theorem _root_.solution
    (hc₁ : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (σ : k →+* ℂ) (P : PPAS X) (y : CxPts p σ) (d : P.RiemannData y.1) (c : Chart (LieVB.omega P.A) P.g), y ∈ ptsIn p σ c.U → ∃ C : Matrix (Fin P.g) (Fin P.g) ℂ, ∀ (U : X.Opens) (W : P.A.left.Opens) (hU : U ≤ LieVB.unitSec P.A ⁻¹ᵁ W) (f : Γ(P.A.left, W)), y ∈ ptsIn p σ U → d.cov W f = C.mulVec (c.crd p σ (LieVB.dUnit P.A hU f) y))
    (hc₂ : ∀ (S : Scheme.{0}) (P : PPAS S) (y : Sp ℂ ⟶ S) (d : P.RiemannData y), (∀ v : epsR ℂ ⟶ d.B, IsTangent v → ∃! w, d.u.IsDiff w v) ∧ (∀ w, ∃! v : epsR ℂ ⟶ d.B, IsTangent v ∧ d.u.IsDiff w v))
    (hc₃ : ∀ (S : Scheme.{0}) (P : PPAS S) (y : Sp ℂ ⟶ S) (d : P.RiemannData y), ((∀ v : epsR ℂ ⟶ d.B, IsTangent v → ∃! w, d.u.IsDiff w v) ∧ (∀ w, ∃! v : epsR ℂ ⟶ d.B, IsTangent v ∧ d.u.IsDiff w v)) → ∀ w : Fin P.g → ℂ, (∀ (W : P.A.left.Opens) (f : Γ(P.A.left, W)), ⊤ ≤ (y ≫ LieVB.unitSec P.A) ⁻¹ᵁ W → d.cov W f ⬝ᵥ w = 0) → w = 0)
    (hc₄ : ∀ (S : Scheme.{0}) (P : PPAS S) (y : Sp ℂ ⟶ S) (d : P.RiemannData y), ∃ d' : P.RiemannData (spMap (starRingEnd ℂ) ≫ y), d'.H = d.H.map star ∧ ∀ (W : P.A.left.Opens) (f : Γ(P.A.left, W)), ⊤ ≤ (y ≫ LieVB.unitSec P.A) ⁻¹ᵁ W → d'.cov W f = star (d.cov W f))
    (hex₀ : ∀ (S : Scheme.{0}) (P : PPAS S) (y : Sp ℂ ⟶ S), Nonempty (P.RiemannData y))
    (hind : ∀ (S : Scheme.{0}) (P : PPAS S) (y : Sp ℂ ⟶ S) (d d' : P.RiemannData y)
      (W : P.A.left.Opens) (f f' : Γ(P.A.left, W)), ⊤ ≤ (y ≫ LieVB.unitSec P.A) ⁻¹ᵁ W →
        HermFrame.form (HermFrame.dualGram d.H) (d.cov W f) (d.cov W f') =
          HermFrame.form (HermFrame.dualGram d'.H) (d'.cov W f) (d'.cov W f')) :
    ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (P : PPAS X) (t : ℝ), 0 < t →
    ∃ h : VMetric p (LieVB.omega P.A) P.g, P.IsDualRiemann t h := by
  intro k _ X p P t ht
  have hE := P.isVB_omega
  have hex : ∀ (σ : k →+* ℂ) (y : CxPts p σ), ∃ (d : P.RiemannData y.1)
      (C : Matrix (Fin P.g) (Fin P.g) ℂ), IsUnit C ∧ ∀ (U : X.Opens) (W : P.A.left.Opens)
      (hU : U ≤ unitSec P.A ⁻¹ᵁ W) (f : Γ(P.A.left, W)), y ∈ ptsIn p σ U →
        d.cov W f = C *ᵥ (hE.pick y).crd p σ (dUnit P.A hU f) y := fun σ y => by
    obtain ⟨d⟩ := hex₀ X P y.1
    obtain ⟨C, h₁, h₂⟩ := exists_isUnit hc₁ hc₂ hc₃ P y d (hE.pick y) (hE.mem_pick y)
    exact ⟨d, C, h₁, h₂⟩
  choose D C hCu hC using hex
  have htc : (0 : ℂ) < (t : ℂ) := by exact_mod_cast ht
  let m (σ : k →+* ℂ) : Met p σ (omega P.A) P.g :=
    Met.ofPt hE (fun y => hE.pick y) (fun y => hE.mem_pick y)
      (fun y => chg (C σ y) (dualGram ((t : ℂ) • (D σ y).H)))
      (fun y => posDef_chg (hCu σ y) (posDef_dualGram ((D σ y).posDef.smul htc)))
  have hindep (σ : k →+* ℂ) (y : CxPts p σ) (d d' : P.RiemannData y.1) (W : P.A.left.Opens)
      (f f' : Γ(P.A.left, W)) (hW : ⊤ ≤ (y.1 ≫ unitSec P.A) ⁻¹ᵁ W) :
      form (dualGram ((t : ℂ) • d.H)) (d.cov W f) (d.cov W f') =
        form (dualGram ((t : ℂ) • d'.H)) (d'.cov W f) (d'.cov W f') := by
    rw [form_dualGram_smul d.posDef ht, form_dualGram_smul d'.posDef ht,
      hind X P y.1 d d' W f f' hW]
  have hform (σ : k →+* ℂ) (y : CxPts p σ) (d : P.RiemannData y.1) (U : X.Opens)
      (W : P.A.left.Opens) (hU : U ≤ unitSec P.A ⁻¹ᵁ W) (f f' : Γ(P.A.left, W))
      (hy : y ∈ ptsIn p σ U) :
      (m σ).form (dUnit P.A hU f) (dUnit P.A hU f') y =
        form (dualGram ((t : ℂ) • d.H)) (d.cov W f) (d.cov W f') := by
    have hG : (m σ).G (hE.pick y) y = chg (C σ y) (dualGram ((t : ℂ) • (D σ y).H)) := by
      change chg ((hE.pick y).tr p σ (hE.pick y) y) _ = _
      rw [Chart.tr_self _ (hE.mem_pick y), chg_one]
    have hW : ⊤ ≤ (y.1 ≫ unitSec P.A) ⁻¹ᵁ W := fun z hz => hU (mem_ptsIn.1 hy) |> fun h => by
      rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
      exact h
    rw [(m σ).form_eq (hE.pick y) (hE.mem_pick y) _ _ hy, hG, form_chg, ← hC σ y U W hU f hy,
      ← hC σ y U W hU f' hy]
    exact hindep σ y _ d W f f' hW
  have hconj (σ σ' : k →+* ℂ) : (m σ).IsConj (m σ') := Met.isConj_of_exists fun y y' e => by
    obtain ⟨d', hH, hcov⟩ : ∃ d' : P.RiemannData y'.1, d'.H = (D σ y).H.map star ∧
        ∀ (W : P.A.left.Opens) (f : Γ(P.A.left, W)), ⊤ ≤ (y.1 ≫ unitSec P.A) ⁻¹ᵁ W →
          d'.cov W f = star ((D σ y).cov W f) := by
      rw [e]
      exact hc₄ X P y.1 (D σ y)
    refine ⟨hE.pick y, hE.mem_pick y, Matrix.ext fun a b => ?_⟩
    have hc := hE.mem_pick y
    obtain ⟨U', W, hx, hle, cc⟩ := Conormal.exists_isChart
      (LieVB.sec_hom (MonObj.one (X := P.A))) (mem_ptsIn.1 hc)
    have hy : y ∈ ptsIn p σ U' := mem_ptsIn.2 hx
    have hy' : y' ∈ ptsIn p σ' U' := (mem_ptsIn_iff_of_conj e).2 hy
    choose f hf using fun a => cc.d_surjective (LieVB.sec_hom (MonObj.one (X := P.A)))
      (resM (omega P.A) hle ((hE.pick y).e a))
    have hW : ⊤ ≤ (y.1 ≫ unitSec P.A) ⁻¹ᵁ W := fun z hz => by
      rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
      exact cc.le (mem_ptsIn.1 hy)
    have e₁ : (m σ).G (hE.pick y) y a b = form (dualGram ((t : ℂ) • (D σ y).H))
        ((D σ y).cov W (f a)) ((D σ y).cov W (f b)) := by
      rw [← (m σ).form_frame _ hc, ← Met.form_resM _ _ _ hle hy, ← hf a, ← hf b]
      exact hform σ y _ U' W cc.le _ _ hy
    have e₂ : (m σ').G (hE.pick y) y' a b = form (dualGram ((t : ℂ) • d'.H))
        (d'.cov W (f a)) (d'.cov W (f b)) := by
      rw [← (m σ').form_frame _ ((mem_ptsIn_iff_of_conj e).2 hc), ← Met.form_resM _ _ _ hle hy',
        ← hf a, ← hf b]
      exact hform σ' y' _ U' W cc.le _ _ hy'
    rw [e₂, map_apply, e₁, hH, hcov _ _ hW, hcov _ _ hW, form_dualGram_conj]
  exact ⟨⟨hE, m, hconj⟩, fun σ y => ⟨⟨D σ y⟩, fun d U W hU f f' hy => hform σ y d U W hU f f' hy⟩⟩
end PPAS
end GlobalTheory
