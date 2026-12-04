-- Prove2me | solution 1 for GlobalTheory.GenericIso.exists_unit_of_genericRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:33:12.311802+00:00
-- url     : https://prove2.me/submissions/e985f6ff-1c0b-44ed-9bf5-45648b3a9561

import Mathlib
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyPullbackGeneric
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_99.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsBundleIsoExtendingGeneric
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePoints
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_5d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBundleIsoExtendingGenericCompleteLocalNorm
import Theorems.hex_a2.hex_56.Thm_GlobalTheory_Algebraise_gs_scal
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_da.hex_f9.Thm_GlobalTheory_AmpleSpan_exists_isRatio
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_a1.hex_92.Thm_GlobalTheory_ExpInt_isUnit_cst
import Theorems.hex_0b.hex_6b.Thm_GlobalTheory_FormalGeneric_IsRatio_vl_eq
import Theorems.hex_cc.hex_37.Thm_GlobalTheory_FormalGeneric_eq_one_of_values
import Theorems.hex_04.hex_ef.Thm_GlobalTheory_FormalGeneric_exists_integral
import Theorems.hex_07.hex_a0.Thm_GlobalTheory_FormalGeneric_exists_isRatio
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_0d.Thm_GlobalTheory_GenericIso_GenericRel_point
import Theorems.hex_c1.hex_4e.Thm_GlobalTheory_IndivisibleSection_gs_scal
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_c1.hex_53.Thm_GlobalTheory_RatioExt_exists_integral
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_47.hex_7f.Thm_GlobalTheory_WeilCube_exists_isRatio
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory.FormalGeneric GlobalTheory.SectionRingIso
namespace GlobalTheory.GenericIso
theorem _root_.solution : Laws → ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R), AdmBase R I → ∀ (D D' : DegData R I) (A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G G' : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ (U : Unif I D A G) (U' : Unif I D' A' G') (hD : IsPullDeg (RingHom.id R) D.toPre D'.toPre) (j : ∀ e : ℕ, thickObj R I e G' ≅ thickObj R I e G), GlobalTheory.GenericIso.LevelIso U.toUnifPre U'.toUnifPre hD j → GlobalTheory.GenericIso.Enough U.toUnifPre U'.toUnifPre hD j → ∀ (Φ : (Over.pullback (jK R)).obj G' ≅ (Over.pullback (jK R)).obj G) (w : LB.Iso (U'.LG.L.pull (pullback.fst G'.hom (jK R))) (U.LG.L.pull (Φ.hom.left ≫ pullback.fst G.hom (jK R)))), GlobalTheory.GenericIso.GenericRel U.toUnifPre U'.toUnifPre hD j Φ w → ∀ (B : Type) [CommRing B] [Algebra R B] (g' : Spec (CommRingCat.of B) ⟶ G'.left) (g : Spec (CommRingCat.of B) ⟶ G.left) (jL : U.LG.L.ι) (jL' : U'.LG.L.ι), IsAdicComplete (I.map (algebraMap R B)) B → g' ≫ G'.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)) → g ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)) → ⊤ ≤ g' ⁻¹ᵁ U'.LG.L.U jL' → ⊤ ≤ g ⁻¹ᵁ U.LG.L.U jL → (∀ (e : ℕ) (Z : Scheme.{0}) (ρ : Z ⟶ Spec (CommRingCat.of B)) (r : Z ⟶ (thickObj R I e G').left), r ≫ (fstG I e G').left = ρ ≫ g' → r ≫ (j e).hom.left ≫ (fstG I e G).left = ρ ≫ g) → ∃ v : Γ(Spec (CommRingCat.of B), ⊤)ˣ, (∀ (Z : Scheme.{0}) (ρ : Z ⟶ Spec (CommRingCat.of B)) (r : Z ⟶ ((Over.pullback (jK R)).obj G').left), r ≫ pullback.fst G'.hom (jK R) = ρ ≫ g' → ∀ z : Z, Geo.Tor.gw w r z jL (fun _ => jL') = gm ρ z ⊤ v) ∧ ∀ (e : ℕ) (Z : Scheme.{0}) (ρ : Z ⟶ Spec (CommRingCat.of B)) (r : Z ⟶ (thickObj R I e G').left) (z : Z) (jM : D.toPre.P.L.ι) (jM' : D'.toPre.P.L.ι), r ≫ (fstG I e G').left = ρ ≫ g' → (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R))) ((U'.gt e).pG.left (r z)) ∈ D.toPre.P.L.U jM → (U'.gt e).pG.left (r z) ∈ D'.toPre.P.L.U jM' → (fstG I e G).left ((j e).hom.left (r z)) ∈ U.LG.L.U jL → (fstG I e G').left (r z) ∈ U'.LG.L.U jL' → Geo.Tor.gw hD.w (r ≫ (U'.gt e).pG.left) z jM jM' * Geo.Tor.gw (U'.w e) r z jM' (fun _ => jL') = Geo.Tor.gw (U.w e) (r ≫ (j e).hom.left) z jM (fun _ => jL) * gm ρ z ⊤ v := by
  intro hL R _ _ I hR D D' A A' G G' _ _ _ _ hG hG' U U' hD j hj hE Φ w hw B _ _ g' g jL jL' hB hg' hg c' c hgg
  haveI := hB
  obtain ⟨v, hv⟩ := exists_isRatio U.toUnifPre U'.toUnifPre hD.w (fun e => (j e).hom.left) g' g jL jL' hD.w_gen
    (fun e => (hj e).2.1) (fun e => (hj e).2.2.1) hg' c' c hgg
  refine ⟨v, fun Z ρ r hr z => ?_, hv⟩
  have hpt := hw.point hL hR hG hG' hE hB hg' hg c' c hgg ρ r hr
  obtain ⟨q₁, e₁, f₁, s₁⟩ : ∃ q₁ : Z ⟶ pullback G.hom (jK R), q₁ = r ≫ Φ.hom.left ∧
      q₁ ≫ pullback.fst G.hom (jK R) = r ≫ Φ.hom.left ≫ pullback.fst G.hom (jK R) ∧
      q₁ ≫ pullback.snd G.hom (jK R) = r ≫ pullback.snd G'.hom (jK R) :=
    ⟨_, rfl, Category.assoc _ _ _, (Category.assoc _ _ _).trans (congrArg (r ≫ ·) (Over.w Φ.hom))⟩
  have m₂ : pullback.fst G.hom (jK R) (q₁ z) ∈ U.LG.L.U jL :=
    (congrArg (fun q : Z ⟶ _ => q z ∈ U.LG.L.U jL) (f₁.trans hpt)).mpr (c trivial)
  have K : ∀ k : ℕ, 1 ≤ k → ∀ s : U.SecK k, vK s q₁ z jL =
      ((Geo.Tor.gw w r z jL (fun _ => jL') * (gm ρ z ⊤ v)⁻¹) ^ k).val * vK s q₁ z jL := by
    intro k hk s
    obtain ⟨c₀, σ₀, hc₀, h₀⟩ := exists_integral U hk s
    obtain ⟨c₁, σ', σ, hc₁, h₁, hσ⟩ := (hE k hk).1 σ₀
    have val : vl σ (q₁ ≫ pullback.fst G.hom (jK R)) z (fun _ => jL) =
        cst ((r ≫ pullback.snd G'.hom (jK R)) ≫ jK R) z c₁ *
          (cst ((r ≫ pullback.snd G'.hom (jK R)) ≫ jK R) z c₀ * vK s q₁ z jL) := by
      have hm : (q₁ ≫ pullback.fst G.hom (jK R)) z ∈ ch U.LG.L (fun _ => jL) := mem_ch.2 m₂
      have b : (q₁ ≫ pullback.fst G.hom (jK R)) ≫ G.hom = (r ≫ pullback.snd G'.hom (jK R)) ≫ jK R := by
        rw [← s₁, Category.assoc, Category.assoc, pullback.condition]
      refine (congrArg (gs _ z (ch U.LG.L fun _ => jL)) (h₁ _)).trans ((gs_mul _ z _ hm _ _).trans
        (congrArg₂ (· * ·) ((gs_res _ z le_top hm _).trans ((ExpInt.gs_scal _ _ z c₁).trans ?_))
          ((h₀ Z q₁ z jL m₂).trans ?_)))
      · rw [b]
      · rw [s₁]
    have t₁ := hw.2 k hk σ' σ hσ Z r z jL jL' ((congrArg (fun q : Z ⟶ _ => q z ∈ U.LG.L.U jL) f₁).mp m₂)
      ((congrArg (fun q : Z ⟶ _ => q z ∈ U'.LG.L.U jL') hr).mpr (c' trivial))
    have t₂ := hv.vl_eq _ _ _ _ _ _ _ _ hg' c' c hgg σ' σ hσ Z ρ z
    rw [← f₁, hr] at t₁
    rw [← hpt, ← f₁] at t₂
    have key : ∀ {T : Type} [CommRing T] (a b : Tˣ) (d₁ d₀ x y t : T), IsUnit d₁ → IsUnit d₀ →
        d₁ * (d₀ * x) = (a ^ k).val * t → d₁ * (d₀ * y) = (b ^ k).val * t → x = ((a * b⁻¹) ^ k).val * y := by
      intro T _ a b d₁ d₀ x y t u₁ u₀ h₁ h₂
      refine u₀.mul_left_cancel (u₁.mul_left_cancel (h₁.trans ?_))
      rw [mul_left_comm d₀, mul_left_comm d₁, h₂, mul_pow, inv_pow, Units.val_mul, _root_.mul_assoc,
        Units.inv_mul_cancel_left]
    exact key _ _ _ _ _ _ _ (ExpInt.isUnit_cst _ z hc₁) (ExpInt.isUnit_cst _ z hc₀)
      (val.symm.trans t₁) (val.symm.trans t₂)
  exact mul_inv_eq_one.1 (eq_one_of_values hL.ample U.toUnifPre q₁ z jL m₂ _ K)
end GlobalTheory.GenericIso
