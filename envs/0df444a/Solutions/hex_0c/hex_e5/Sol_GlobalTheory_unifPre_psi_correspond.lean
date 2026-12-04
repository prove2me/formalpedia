-- Prove2me | solution 1 for GlobalTheory.unifPre_psi_correspond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:10:12.902516+00:00
-- url     : https://prove2.me/submissions/7de662d8-b27f-4c94-a7d5-0a3ccf911958

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_1b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombEqZeroIffExpansionCombEqZero
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
import Theorems.hex_45.hex_2a.Thm_GlobalTheory_PsiCompare_levelOneEq_of_expandsAt
import Theorems.hex_47.hex_7d.Thm_P2M_GlobalTheory_PsiCompare_fam_B_comp_a9537bdcf3ea
import Theorems.hex_ef.hex_d1.Thm_GlobalTheory_PsiCompare_psi_maps
import Theorems.hex_72.hex_93.Thm_GlobalTheory_ExpTrans_sec_val
import Theorems.hex_de.hex_5f.Thm_GlobalTheory_GenericSectionBasis_exists_secK_basis
import Theorems.hex_14.hex_b0.Thm_GlobalTheory_IntegralExpansionLocal_isUnit_cst_of_ne_zero
import Theorems.hex_4f.hex_4a.Thm_GlobalTheory_IntegralExpansion_sval_of_secScal
import Theorems.hex_c3.hex_b0.Thm_GlobalTheory_PullIntegral_sval_of_secScal
import Theorems.hex_c2.hex_f0.Thm_GlobalTheory_SecPull_existsUnique_secPull
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_ThetaScalar_eq_zero_of_sval
import Theorems.hex_0a.hex_c7.Thm_GlobalTheory_ThetaScalar_sval_eq_zero
import Theorems.hex_53.hex_95.Thm_GlobalTheory_comb_eq_zero_iff_expansion_comb_eq_zero
import Theorems.hex_2b.hex_41.Thm_GlobalTheory_expandsAt_transport
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.PsiCompare
namespace GlobalTheory
theorem _root_.solution : GlobalFnsSt → SecBaseChangeSt → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (I : Ideal R), AdmBase R I → ∀ (D D' : DegData R I) (A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (U : UnifPre I D A G) (U' : UnifPre I D' A' G) (wL : LB.Iso U'.LG.L (U.LG.L.pull (𝟙 G.left))) (he : eSec G ≫ 𝟙 G.left = 𝟙 _ ≫ eSec G), wL.IsGen → LB.Gen.Maps (LB.linCombIso wL (K := PUnit) (fun _ => eSec G) (fun _ => 1)) U'.LG.rig (rigPullOf (𝟙 G.left) (𝟙 _) he U.LG.L U.LG.rig) → U.ExpBij 1 → U'.ExpBij 1 → ∀ (Φ : D'.toPre.P.A ≅ D.toPre.P.A) (w : LB.Iso D'.toPre.P.L (D.toPre.P.L.pull Φ.hom.left)), (w.IsGen ∧ ∀ e : ℕ, (U'.gt e).pG.left ≫ Φ.hom.left = (U.gt e).pG.left ∧ (∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e G).left) (z : Z) (jM : D.toPre.P.L.ι) (jM' : D'.toPre.P.L.ι) (jL : U.LG.L.ι) (jL' : U'.LG.L.ι), (U.gt e).pG.left (r z) ∈ D.toPre.P.L.U jM → (U'.gt e).pG.left (r z) ∈ D'.toPre.P.L.U jM' → (fstG I e G).left (r z) ∈ U.LG.L.U jL → (fstG I e G).left (r z) ∈ U'.LG.L.U jL' → Geo.Tor.gw w (r ≫ (U'.gt e).pG.left) z jM jM' * Geo.Tor.gw (U'.w e) r z jM' (fun _ => jL') = Geo.Tor.gw (U.w e) r z jM (fun _ => jL) * Geo.Tor.gw wL (r ≫ (fstG I e G).left) z jL jL')) → (IsMonHom Φ.hom ∧ Geo.Tor.PMaps w (K := PUnit) (fun _ => eSec D'.toPre.P.A) (fun _ => eSec D.toPre.P.A) (fun _ => 1) D'.toPre.rig D.toPre.rig (𝟙 _)) → ∀ xe : D'.toPre.X ≃+ D.toPre.X, ((∀ x, D'.toPre.c x ≫ Φ.hom = D.toPre.c (xe x)) ∧ ∀ e : ℕ, ((U'.gt e).pG.left ≫ Φ.hom.left = (𝟙 _) ≫ (U.gt e).pG.left ∧ ∀ x : D'.toPre.X, (∀ κ : Fin 4, D'.toPre.Oφ (U'.gt e).pG x κ ≫ Φ.hom.left = (𝟙 _) ≫ D.toPre.Oφ (U.gt e).pG (xe x) κ) ∧ Geo.Tor.PMaps w (D'.toPre.Oφ (U'.gt e).pG x) (D.toPre.Oφ (U.gt e).pG (xe x)) Oinvε ((U'.gt e).t x) ((U.gt e).t (xe x)) (𝟙 _))) → ∀ x, Geo.Tor.PMaps w (K := PUnit) (fun _ => D'.toPre.xK x) (fun _ => D.toPre.xK (xe x)) (fun _ => -1) (D'.toPre.psi x) (D.toPre.psi (xe x)) (𝟙 _) := by
  intro hG hS R _ _ _ I hR D D' A A' G _ _ hsa U U' wL _ hwL _ hU hU' Φ w ⟨hw, hlev⟩ ⟨hΦ, hrig⟩ xe ⟨hc, ht⟩
  have hL := D.toPre.P.isLB
  have hL' := D'.toPre.P.isLB
  obtain ⟨b, -, hb⟩ := GenericSectionBasis.exists_secK_basis hS R I D A G U 1 le_rfl
  let i₀ : Fin (1 ^ A.g) := ⟨0, by rw [one_pow]; exact Nat.one_pos⟩
  have hs : ¬ ∀ j, (b i₀).f j = 0 := fun h0 => by
    obtain ⟨c, -, hc⟩ := hb SecOps.secZero
    have e₁ := hc 0 (fun j => by simp [scal]; rfl)
    have e₂ := hc 1 (fun j => by
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      obtain rfl : i = i₀ := Fin.ext (by have := i.2; simp only [one_pow] at this; show i.1 = 0; omega)
      rw [h0 j, MulZeroClass.mul_zero])
    exact one_ne_zero (congrFun (e₂.trans e₁.symm) i₀)
  obtain ⟨E, ⟨r, hr, σ, f, hσ, -, hE⟩, -⟩ := hU.1 (b i₀)
  have hφ := fun x => famφB_comp Φ.hom (hc x)
  obtain ⟨σ', hσ', -⟩ := SecPull.existsUnique_secPull _ _ _ _ _ _ _ U.LG.isLB U'.LG.isLB wL hwL (Fin 1)
    (fun _ => 𝟙 G.left) (fun _ => 𝟙 G.left) (fun _ => ((1 : ℕ) : ℤ)) (𝟙 G.left) (fun _ => rfl) σ
  choose f' hf' using fun x => (SecPull.existsUnique_secPull _ _ _ _ _ _ _ hL hL' w hw (Fin 4)
    (D'.toPre.famφB x) (D.toPre.famφB (xe x)) (DegPre.famε 1) Φ.hom.left (hφ x) (f (xe x))).exists
  have hE' : ∀ e, U'.ExpandsAt e 1 σ' f' := fun e =>
    expandsAt_transport R R I I D D' A A' G G U U' Φ.hom.left w xe (𝟙 _) wL hw hwL hφ e e 1 (𝟙 _)
      ⟨(Category.id_comp _).trans (Category.comp_id _).symm, ht e, fun Z ρ z jM jM' jL jL' h₁ h₂ h₃ h₄ => by
        rw [Category.comp_id]
        exact (hlev e).2 Z ρ z jM jM' jL jL'
          ((congrArg (fun q => q (ρ z) ∈ D.toPre.P.L.U jM) (hlev e).1).mp h₁) h₂ h₃ h₄⟩ σ σ' f f' hσ' hf' (hE e)
  refine psi_maps Φ.hom w hw hrig xe hc f f' (fun x Z ρ z J J' hJ hJ' =>
      ExpTrans.sec_val w _ _ _ Φ.hom.left (hφ x) (f (xe x)) (f' x) ρ z (hf' x _ ρ z) hJ hJ')
    (levelOneEq_of_expandsAt hG hR U hU σ f hE) (levelOneEq_of_expandsAt hG hR U' hU' σ' f' hE') fun h0 => hs ?_
  have H := (comb_eq_zero_iff_expansion_comb_eq_zero R I hR D' A' G U' 1 1 ![1] ![σ'] ![f']
    (fun i => by fin_cases i; exact hE')).2 hsa.geomConnected (fun α j => by
      simpa [scal] using h0 α j)
  have H' : ∀ j, σ'.f j = 0 := fun j => by simpa [scal] using H j
  refine ThetaScalar.eq_zero_of_sval U.LG.isLB _ fun y J hJ => ?_
  choose J' hJ' using fun ψ : pullback G.hom (jK R) ⟶ G.left => exists_chart U'.LG.isLB (ψ y)
  have e₁ := PullIntegral.sval_of_secScal hσ (𝟙 _) y hJ
  have e₂ := ExpTrans.sec_val wL _ _ _ (𝟙 G.left) (fun _ => rfl) σ σ' (𝟙 _ ≫ pullback.fst G.hom (jK R)) y
    (hσ' _ _ y) hJ hJ'
  rw [ThetaScalar.sval_eq_zero σ' H' _ y hJ', MulZeroClass.mul_zero, Category.comp_id, e₁] at e₂
  have e₃ : gs (𝟙 _) y ⊤ (scal (pullback.snd G.hom (jK R) ≫ jK R) r) =
      cst (pullback.snd G.hom (jK R) ≫ jK R) y r :=
    (gs_pull (𝟙 _) (pullback.snd G.hom (jK R) ≫ jK R) y ⊤ trivial _).trans (by rw [Category.id_comp]; rfl)
  rw [e₃] at e₂
  exact (IntegralExpansionLocal.isUnit_cst_of_ne_zero _ y hr).mul_right_eq_zero.1 e₂
end GlobalTheory
