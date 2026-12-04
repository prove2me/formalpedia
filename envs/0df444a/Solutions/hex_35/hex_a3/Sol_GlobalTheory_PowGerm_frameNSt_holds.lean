-- Prove2me | solution 1 for GlobalTheory.PowGerm.frameNSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:03:48.606042+00:00
-- url     : https://prove2.me/submissions/6f022ed9-2b61-4e70-aa97-e70b072bbf3c

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_37.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFramesEL
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameNStHolds
import Theorems.hex_68.hex_2b.Thm_GlobalTheory_PowGerm_FrameN_val_along
import Theorems.hex_a6.hex_00.Thm_GlobalTheory_PowGerm_FrameN_core_iff
import Theorems.hex_d3.hex_6c.Thm_GlobalTheory_PowGerm_FrameN_corr_genCast
import Theorems.hex_49.hex_d7.Thm_GlobalTheory_PowGerm_FrameN_zV_pr
import Theorems.hex_98.hex_57.Thm_GlobalTheory_PowGerm_FrameN_coef_cpy
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PowGerm_FrameN_trunc_cpy
import Theorems.hex_01.hex_73.Thm_GlobalTheory_PowGerm_FrameN_pow_ext
import Theorems.hex_70.hex_5b.Thm_GlobalTheory_PowGerm_FrameN_val_cast_prod
import Theorems.hex_2d.hex_ed.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_JetTr_jetCoef_alg
import Theorems.hex_d8.hex_1f.Thm_GlobalTheory_BoxFamily_exists_boxPull_gen
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_a1.hex_05.Thm_GlobalTheory_PowGerm_frame1St_holds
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.PowGerm
open GlobalTheory.BoxFamily FrameN
namespace GlobalTheory.PowGerm
theorem _root_.solution : FrameNSt := by
  intro E _ _ _ H V _ _ _ _ t P d FT act ph1 ph2 sy ad tg xT eT wPT hch hfr hpr n D' A' G' _ _ pD pA pG U' PU
  obtain ⟨τ₁, g₁, el, tr⟩ := frame1St_holds E H V t P d FT act ph1 ph2 sy ad tg xT eT wPT hch hfr hpr
  have hM : P.U.LG.L.IsLB := P.U.LG.isLB
  have hM' : U'.LG.L.IsLB := U'.LG.isLB
  have ex : ∀ m, ∃ τ : LB.Gen (LB.LinComb U'.LG.L (Y := Sp (Jet V (Fin n × Fin d) m)) (K := Fin 1)
      (fun _ => (zV pG xT m).left) (fun _ => (1 : ℤ))), τ.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Sp (Jet V (Fin n × Fin d) m)) (y : Z) (J J'), Good P.U.LG.L y J → Good U'.LG.L y J' →
        om PU.wL y J J' (r ≫ (zV pG xT m).left) * val τ r y J' = ∏ i, val (τ₁ m) (r ≫ cpy V n d m i) y J := by
    intro m
    obtain ⟨τ, hτ, hv⟩ := exists_boxPull_gen (pr := fun i => (pG.pr i).left) PU.wL PU.wL_gen hM hM' (K := Fin 1)
      (φ' := fun _ => (zV pG xT m).left) (φ := fun _ _ => (xT m).left) (ε := fun _ => 1) (cpy V n d m)
      (fun i _ => zV_pr pG xT m i) (fun _ => τ₁ m) (fun _ => g₁ m)
    refine ⟨τ, hτ, fun Z r y J J' hJ hJ' => ?_⟩
    have := hv Z r y J J' hJ hJ'
    rwa [Fin.prod_univ_one, zpow_one] at this
  choose τ hτ hv using ex
  refine ⟨τ, hτ, fun htr m y J' hJ' => ?_, fun F _ _ _ _ q σ' f => forall_congr' fun m => exists_congr fun z => ?_⟩
  · obtain ⟨J, hJ⟩ := exists_good_at hM y
    have c : ∀ i, val (τ₁ (m + 1)) (spMap ((jetTrunc : Jet V (Fin n × Fin d) (m + 1) →ₐ[V] Jet V (Fin n × Fin d) m) :
        Jet V (Fin n × Fin d) (m + 1) →+* Jet V (Fin n × Fin d) m) ≫ cpy V n d (m + 1) i) y J =
        val (τ₁ m) (𝟙 _ ≫ cpy V n d m i) y J := fun i => by
      rw [trunc_cpy, Category.id_comp]
      exact (val_along hM _ _ _ _ (tr htr m) _ y J hJ).trans (by rw [Category.comp_id])
    have ez : spMap ((jetTrunc : Jet V (Fin n × Fin d) (m + 1) →ₐ[V] Jet V (Fin n × Fin d) m) :
        Jet V (Fin n × Fin d) (m + 1) →+* Jet V (Fin n × Fin d) m) ≫ (zV pG xT (m + 1)).left = 𝟙 _ ≫ (zV pG xT m).left := by
      refine pow_ext pG _ _ ?_ fun i => ?_
      · rw [Category.id_comp, Category.assoc, Over.w, Over.w]
        exact Over.w (Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetTrunc : Jet V (Fin n × Fin d) (m + 1) →ₐ[V] Jet V (Fin n × Fin d) m))
      · rw [Category.id_comp, Category.assoc, zV_pr, zV_pr, ← Category.assoc, trunc_cpy, Category.assoc]
        exact congrArg (fun q => cpy V n d m i ≫ q.left) (hch.trunc m)
    have e := (hv (m + 1) _ _ y J J' hJ hJ').trans ((Finset.prod_congr rfl fun i _ => c i).trans
      (hv m _ _ y J J' hJ hJ').symm)
    rw [ez] at e
    exact mul_left_cancel e
  · have pts : z ≫ (CartesianMonoidalCategory.fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G')).left =
        spMap (algebraMap F (Jet F (Fin n × Fin d) m)) →
        ((∀ i, z ≫ UnifPre.gFK (R := V) (G := G') F ≫ (pG.pr i).left = jptN xT F n m i) ↔
          z ≫ UnifPre.gFK (R := V) (G := G') F =
            spMap (jetCoef (algebraMap V F) (Fin n × Fin d) m) ≫ (zV pG xT m).left) := by
      intro h₀
      have hp : ∀ i, (spMap (jetCoef (algebraMap V F) (Fin n × Fin d) m) ≫ (zV pG xT m).left) ≫ (pG.pr i).left =
          jptN xT F n m i := fun i => by
        rw [Category.assoc, zV_pr, ← Category.assoc, coef_cpy, jptN]
      refine ⟨fun h => pow_ext pG _ _ ?_ fun i => ?_, fun h i => ?_⟩
      · have hg : UnifPre.gFK (R := V) (G := G') F ≫ G'.hom =
            (CartesianMonoidalCategory.fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G')).left ≫
              (TFK (R := V) F).hom ≫ jK V := by
          rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc, Over.w]
          exact congrArg (· ≫ jK V) (Over.w (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G')))
        rw [Category.assoc, hg, ← Category.assoc, h₀, Category.assoc _ (zV pG xT m).left, Over.w (zV pG xT m)]
        show spMap _ ≫ spMap (algebraMap (FractionRing V) F) ≫ spMap (algebraMap V (FractionRing V)) =
          spMap _ ≫ spMap (algebraMap V (Jet V (Fin n × Fin d) m)) ≫ 𝟙 _
        simp only [spMap, Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rw [JetTr.jetCoef_alg, ← IsScalarTower.algebraMap_eq]
      · rw [hp, Category.assoc, h]
      · rw [← Category.assoc, h, hp]
    have core := fun hzg => core_iff (pr := fun i => (pG.pr i).left) hM hM' PU.wL PU.wL_gen (τ₁ m) (g₁ m) (cpy V n d m)
      (zV_pr pG xT m) (τ m) (hτ m) (hv m) (spMap (jetCoef (algebraMap V F) (Fin n × Fin d) m))
      (UnifPre.gFK (R := V) (G := G') F) z hzg q
      (genCast (congrArg RigLB.L P.bundle).symm _ _ (GeneratorPullback.finProdGen t.PP.L (J := Fin n) _ _ fun i =>
        LB.pullGen t.PP.L _ _ (genPowG t _ _ (eLG t (𝟙 (Sp V)) d xT act eT wPT m) q) (jcN V F d n m i)))
      (fun y J hJ => (val_cast_prod t _ _ _ _ _ q _ y J hJ).trans (Finset.prod_congr rfl fun i _ => by
        rw [coef_cpy]
        have := val_along hM _ _ _ _ (el m) (jcN V F d n m i) y J hJ
        rw [Category.comp_id] at this
        exact congrArg (· ^ q) this.symm)) σ' (toΓ _ (psJet m f))
    constructor
    · rintro ⟨a, b, h₀, h₁, h₂, h₃, h₄⟩
      have hzg := (pts h₀).1 h₁
      exact ⟨h₀, hzg, (core hzg).1 ⟨a, b, h₂, (corr_genCast _ _ _).1 h₃, h₄⟩⟩
    · rintro ⟨h₀, hzg, h⟩
      obtain ⟨a, b, h₂, h₃, h₄⟩ := (core hzg).2 h
      exact ⟨a, b, h₀, (pts h₀).2 hzg, h₂, (corr_genCast _ _ _).2 h₃, h₄⟩
end GlobalTheory.PowGerm
