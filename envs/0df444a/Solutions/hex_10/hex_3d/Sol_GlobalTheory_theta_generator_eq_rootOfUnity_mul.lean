-- Prove2me | solution 1 for GlobalTheory.theta_generator_eq_rootOfUnity_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:13:26.758887+00:00
-- url     : https://prove2.me/submissions/cdc0dfc7-41d0-4bec-a1a9-8fd350cde8cb

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqOfDominantGeometricPointsOfUnramified
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_2a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaGeneratorEqRootOfUnityMul
import Theorems.hex_50.hex_46.Thm_GlobalTheory_AutFin_exists_pow_eq_one
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_ee.hex_63.Thm_GlobalTheory_AutFin_Acts_unique
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_AutFin_exists_comparison
import Theorems.hex_2a.hex_a1.Thm_GlobalTheory_AutFin_gen_of_secGen
import Theorems.hex_f3.hex_92.Thm_GlobalTheory_AutFin_rigIso_iff
import Theorems.hex_a6.hex_46.Thm_GlobalTheory_AutFin_acts_of_cancel
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_6e.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabMap_iso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
namespace GlobalTheory
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (S : Type) [CommRing S] [IsDomain S] [CharZero S] [Algebra ℚ S] (t' : SAB H (Sp S)) (x : Sp S ⟶ Xo.X) (m m' : SABMap t' Xo.univ.t x) (w : LB.Iso t'.PP.L (Xo.univ.t.PP.L.pull m.φ)) (w' : LB.Iso t'.PP.L (Xo.univ.t.PP.L.pull m'.φ)) (σ σ' : LB.Sec t'.PP.L) (s1 : LB.Sec (Xo.univ.t.PP.L.pull m.φ)) (s1' : LB.Sec (Xo.univ.t.PP.L.pull m'.φ)) (s : LB.Sec (PPx x)), SecGen x s → RigIso m w → RigIso m' w' → IsoMaps w σ s1 → IsoMaps w' σ' s1' → (∀ g : t'.G.left ⟶ Gx x, g ≫ (CartesianMonoidalCategory.snd (Over.mk x) Xo.univ.t.G).left = m.φ → g ≫ (CartesianMonoidalCategory.fst (Over.mk x) Xo.univ.t.G).left = t'.G.hom → ∀ j (h : (Xo.univ.t.PP.L.pull m.φ).U j ≤ g ⁻¹ᵁ (PPx x).U (fun _ => j PUnit.unit)), s1.f j = (g.appLE _ _ h).hom (s.f (fun _ => j PUnit.unit))) → (∀ g : t'.G.left ⟶ Gx x, g ≫ (CartesianMonoidalCategory.snd (Over.mk x) Xo.univ.t.G).left = m'.φ → g ≫ (CartesianMonoidalCategory.fst (Over.mk x) Xo.univ.t.G).left = t'.G.hom → ∀ j (h : (Xo.univ.t.PP.L.pull m'.φ).U j ≤ g ⁻¹ᵁ (PPx x).U (fun _ => j PUnit.unit)), s1'.f j = (g.appLE _ _ h).hom (s.f (fun _ => j PUnit.unit))) → ∃ (ζ : S) (N : ℕ), 0 < N ∧ ζ ^ N = 1 ∧ ∀ i, σ'.f i = constFn t'.G.hom _ ζ * σ.f i := by
  intro h₁ _ E _ _ _ H Dw l Xo _ S _ _ _ _ t' x m m' w w' σ σ' s1 s1' s hgen hw hw' hI hI' hs hs'
  obtain ⟨g, gs₁, gf₁, K⟩ := AutFin.exists_comparison m hI hs
  obtain ⟨g', gs₂, gf₂, K'⟩ := AutFin.exists_comparison m' hI' hs'
  obtain ⟨pw, rw₁⟩ := (AutFin.rigIso_iff m w).1 hw
  obtain ⟨pw', rw₂⟩ := (AutFin.rigIso_iff m' w').1 hw'
  have G := AutFin.gen_of_secGen m pw hgen gs₁ gf₁ K
  have G' := AutFin.gen_of_secGen m' pw' hgen gs₂ gf₂ K'
  obtain ⟨ψ, hψ, hφ, -⟩ := sabMap_iso m' m rfl rfl
  let θ : Aut t'.G := ψ
  obtain ⟨N, hN, hθN⟩ := AutFin.exists_pow_eq_one h₁.mulN h₁.serre Xo.univ.proper Xo.univ.ample Xo.univ.ktriv m m' θ hφ
  obtain ⟨ζ, hζ, -⟩ := G σ'
  have hgg : g' = θ.hom.left ≫ g := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      exact gf₂.trans ((Over.w θ.hom).symm.trans (congrArg (θ.hom.left ≫ ·) gf₁.symm))
    · rw [Category.assoc]
      exact gs₂.trans (hφ.symm.trans (congrArg (θ.hom.left ≫ ·) gs₁.symm))
  subst hgg
  have he : eSec t'.G ≫ θ.hom.left = eSec t'.G := congrArg (fun q => q.left) (IsMonHom.one_hom ψ.hom)
  have hL := t'.PP.isLB
  have act₁ : AutFin.Acts t'.G.hom (eSec t'.G) t'.PP.rig σ θ.hom.left ζ :=
    AutFin.acts_of_cancel hL Xo.univ.t.PP.isLB (m'.base.trans m.base.symm) hφ he pw pw' rw₁ rw₂ hζ K K'
  have actn : ∀ n : ℕ, AutFin.Acts t'.G.hom (eSec t'.G) t'.PP.rig σ (θ ^ (n + 1)).hom.left (ζ ^ (n + 1)) := by
    intro n
    induction n with
    | zero => rwa [zero_add, pow_one, pow_one]
    | succ n ih =>
      rw [pow_succ θ (n + 1), pow_succ ζ (n + 1)]
      exact ih.comp hL (Over.w θ.hom) he act₁
  have actN := actn N
  rw [pow_succ θ, hθN, one_mul] at actN
  have := t'.semi.smooth
  have := t'.semi.geomConnected
  have hab : IsAbelianScheme t'.G :=
    ⟨inferInstance, inferInstance, MorphismProperty.of_isPullback (P := @IsProper) m.cart.1 Xo.univ.proper, ‹_›⟩
  have key := AutFin.Acts.unique hL (Over.w (MonObj.one (X := t'.G))) (h₁.globalFns _ _ hab).2 he act₁ actN
  have hpow : ζ = ζ ^ (N + 1) := (G σ').unique hζ fun i => (hζ i).trans (key i)
  have hne : ζ ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha, -⟩ := G' σ
    have h0 : ∀ U, constFn t'.G.hom U (0 : S) = 0 := fun U => by simp [constFn]
    have h1 : ∀ U, constFn t'.G.hom U (1 : S) = 1 := fun U => by simp [constFn]
    refine zero_ne_one ((G σ).unique (fun i => ?_) fun i => ?_)
    · rw [h0, zero_mul, ha i, hζ i, h0, zero_mul, mul_zero]
    · rw [h1, one_mul]
  refine ⟨ζ, N, hN, mul_right_cancel₀ hne ?_, hζ⟩
  rw [← pow_succ, one_mul]
  exact hpow.symm
end GlobalTheory
