-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFrames.exists_local_eigenframes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:55:29.796334+00:00
-- url     : https://prove2.me/submissions/b5a33491-0cd6-41c6-ba44-ef61188439b2

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_e1.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalLieModelExtendsStatement
import Definitions.hex_fc.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFrameSpecializesStatement
import Definitions.hex_21.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenvectorComplexPointStatement
import Definitions.hex_1b.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsActionComplexPointStatement
import Definitions.hex_17.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointValueHolomorphic
import Theorems.hex_3b.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_LocFrames_exists_lift_vec
import Theorems.hex_ce.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_LocFrames_isEigFrame_of_values
import Theorems.hex_00.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_LocFrames_ring_eq
import Theorems.hex_e6.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_LocFrames_lieMult_at
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_9f.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_dual_comp
import Theorems.hex_50.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_lift
import Theorems.hex_63.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_spMap_dual_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_8c.hex_ae.Thm_GlobalTheory_T_eigen_lattice_vector_bundle
import Theorems.hex_8e.hex_45.Thm_GlobalTheory_T_local_lie_model_extends
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFrames
open GlobalTheory.CompanionTheory.Ar.LieVB GlobalTheory.CompanionTheory.Ar.LieTangent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.CompanionTheory.Ar.LocFrames
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (U : Set (Xo.XF c)) (Z : CptOver Y U) (τ : E →+* ℂ) (σ : c.F →+* ℂ) (y₀ : Sp ℂ ⟶ Xo.XF c), (Function.Injective β ∧ IsNoetherianRing O ∧ ∀ x : c.F, ∃ a b : O, β b ≠ 0 ∧ x * β b = β a) → τ (H.rt : E) = H.rt0 → y₀ ≫ pullback.snd _ _ = spMap σ → Set.range y₀ ⊆ U → ∃ (V₀ : (Xo.XF c).Opens) (hV₀ : IsAffineOpen V₀) (c₁ : Fin D.p → Z.V) (c₂ : Fin D.q → Z.V) (vR : Fin D.p → (epsAt (under hV₀.fromSpec) ⟶ Xo.univ.t.G)) (wR : Fin D.q → (epsAt (under hV₀.fromSpec) ⟶ Xo.univ.t.G)), ⊤ ≤ y₀ ⁻¹ᵁ V₀ ∧ LinearIndependent Z.Ω c₁ ∧ Submodule.span Z.Ω (Set.range c₁) = eigSp Z.ρ (Z.inc.comp (tauIn c τ)) ∧ LinearIndependent Z.Ω c₂ ∧ Submodule.span Z.Ω (Set.range c₂) = eigSp Z.ρ (Z.inc.comp (tauIn c (ComplexEmbedding.conjugate τ))) ∧ ∀ (χ : Γ(Xo.XF c, V₀) →+* ℂ) (v : Vecs (spMap χ ≫ hV₀.fromSpec) D.p) (w : Vecs (spMap χ ≫ hV₀.fromSpec) D.q), (spMap χ ≫ hV₀.fromSpec) ≫ pullback.snd _ _ = spMap σ → Set.range (spMap χ ≫ hV₀.fromSpec) ⊆ U → (∀ a, (v a).left = spMap (dualMap χ) ≫ (vR a).left) → (∀ j, (w j).left = spMap (dualMap χ) ≫ (wR j).left) → IsFramed U τ σ (spMap χ ≫ hV₀.fromSpec) v w ∧ (∀ i, ∃ v', Z.M.ValAt ((spMap χ ≫ hV₀.fromSpec) ≫ Y.j) (c₁ i) v' ∧ SameVec Y (spMap χ ≫ hV₀.fromSpec) (v i) v') ∧ ∀ j, ∃ w', Z.M.ValAt ((spMap χ ≫ hV₀.fromSpec) ≫ Y.j) (c₂ j) w' ∧ SameVec Y (spMap χ ≫ hV₀.fromSpec) (w j) w' := by
  intro E _ _ _ H D l Xo c O _ β Y U Z τ σ y₀ hO hτ hy₀ hr₀
  obtain ⟨hv1, hv2, h3, -⟩ := GlobalTheory.T.eigen_lattice_vector_bundle E H D l Xo c O β Y U Z τ hO hτ
  haveI : Smooth Y.t.G.hom := Y.t.semi.smooth
  have hsp : ∀ y : Sp ℂ ⟶ Xo.XF c, Set.range y ⊆ U → genPt (Z.ξ₀ ≫ Y.j) ⤳ centre (y ≫ Y.j) := fun y hy => by
    have h1 : genPt Z.ξ₀ ⤳ y (IsLocalRing.closedPoint ℂ) := (Z.closure _).1 (hy ⟨_, rfl⟩)
    have h2 := h1.map Y.j.continuous
    simp only [genPt, centre, Scheme.Hom.comp_apply]
    exact h2
  have hfib : ∀ (y : Sp ℂ ⟶ Xo.XF c) (h : genPt (Z.ξ₀ ≫ Y.j) ⤳ centre (y ≫ Y.j)),
      (⟨centre (y ≫ Y.j), h⟩ : Cpt (Z.ξ₀ ≫ Y.j)) ∈ Z.genFib := fun y h =>
    ⟨Y.jQ (y (IsLocalRing.closedPoint ℂ)), by
      simp only [Model.j, centre, Scheme.Hom.comp_apply]⟩
  let p₀ : Cpt (Z.ξ₀ ≫ Y.j) := ⟨centre (y₀ ≫ Y.j), hsp y₀ hr₀⟩
  obtain ⟨N₁, hp₁, c₁, hs₁, hf₁⟩ := hv1 p₀ (hfib y₀ _)
  obtain ⟨N₂, hp₂, c₂, hs₂, hf₂⟩ := hv2 p₀ (hfib y₀ _)
  have hc₁ : ∀ i, c₁ i ∈ Z.M.lat p₀ := fun i => by
    have : c₁ i ∈ Z.eig τ p₀ := by
      rw [(hf₁ p₀ (hfib y₀ _) hp₁).2]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact this.1
  have hc₂ : ∀ i, c₂ i ∈ Z.M.lat p₀ := fun i => by
    have : c₂ i ∈ Z.eig (ComplexEmbedding.conjugate τ) p₀ := by
      rw [(hf₂ p₀ (hfib y₀ _) hp₂).2]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact this.1
  obtain ⟨R, _, x, _, F, _, _, MR, e, hpx, hxN, hext⟩ := GlobalTheory.T.local_lie_model_extends Y.X Y.t.G Z.Ω (Z.ξ₀ ≫ Y.j) Z.V Z.M p₀
    (N₁ ⊓ N₂) (Fin D.p ⊕ Fin D.q) (Sum.elim c₁ c₂) ⟨hp₁, hp₂⟩ (by rintro (i | i); exacts [hc₁ i, hc₂ i])
  let W : (Xo.XF c).Opens := Y.j ⁻¹ᵁ x.opensRange
  have hW : y₀ (IsLocalRing.closedPoint ℂ) ∈ W := by
    change Y.j (y₀ (IsLocalRing.closedPoint ℂ)) ∈ x.opensRange
    have : centre (y₀ ≫ Y.j) ∈ x.opensRange := hpx
    simpa only [centre, Scheme.Hom.comp_apply] using this
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hyV, hVW⟩ := (Xo.XF c).isBasis_affineOpens.exists_subset_of_mem_open hW W.isOpen
  replace hV₀ : IsAffineOpen V₀ := hV₀
  have hrange : Set.range (hV₀.fromSpec ≫ Y.j) ⊆ Set.range x := by
    rintro _ ⟨t, rfl⟩
    have h1 : hV₀.fromSpec t ∈ V₀ := by
      have : hV₀.fromSpec t ∈ Set.range hV₀.fromSpec := ⟨t, rfl⟩
      rwa [hV₀.range_fromSpec] at this
    exact hVW h1
  obtain ⟨a, ha⟩ : ∃ a : R →+* Γ(Xo.XF c, V₀), spMap a ≫ x = hV₀.fromSpec ≫ Y.j :=
    ⟨(Spec.preimage (IsOpenImmersion.lift x (hV₀.fromSpec ≫ Y.j) hrange)).hom, by
      change Spec.map (CommRingCat.ofHom (Spec.preimage (IsOpenImmersion.lift x _ hrange)).hom) ≫ x = _
      rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]⟩
  let t : Fin D.p ⊕ Fin D.q → (epsAt (hV₀.fromSpec ≫ Y.j) ⟶ Y.t.G) := fun i => epsBase a ha ≫ MR.pt (e i)
  choose vR hvR using fun i => exists_lift_vec Y hV₀.fromSpec (t i)
  refine ⟨V₀, hV₀, c₁, c₂, fun i => vR (Sum.inl i), fun i => vR (Sum.inr i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Scheme.preimage_eq_top_of_closedPoint_mem (R := CommRingCat.of ℂ) y₀ hyV).ge
  · exact (hf₁ p₀ (hfib y₀ _) hp₁).1
  · exact hs₁
  · exact (hf₂ p₀ (hfib y₀ _) hp₂).1
  · exact hs₂
  intro χ v w hσ hr hv hw
  let y : Sp ℂ ⟶ Xo.XF c := spMap χ ≫ hV₀.fromSpec
  have h := hsp y hr
  let q : Cpt (Z.ξ₀ ≫ Y.j) := ⟨centre (y ≫ Y.j), h⟩
  have hqr : q.1 ∈ x.opensRange := hrange ⟨spMap χ (IsLocalRing.closedPoint ℂ), rfl⟩
  have hqx : (Y.X.fromSpecStalk q.1) (IsLocalRing.closedPoint (Y.X.presheaf.stalk q.1)) ∈ x.opensRange := by
    rw [Scheme.fromSpecStalk_closedPoint]
    exact hqr
  obtain ⟨ψ, hψ⟩ := exists_lift (A := Y.X.presheaf.stalk q.1) x (Y.X.fromSpecStalk q.1) hqx
  have hring : (Scheme.stalkClosedPointTo (y ≫ Y.j)).hom.comp ψ = χ.comp a := by
    refine ring_eq x (y ≫ Y.j) ψ hψ _ ?_
    have e2 : spMap (χ.comp a) = spMap χ ≫ spMap a := by
      simp only [spMap, ← Spec.map_comp]; rfl
    rw [e2, Category.assoc, ha, ← Category.assoc]
  have hχ : spMap χ ≫ hV₀.fromSpec ≫ Y.j = y ≫ Y.j := (Category.assoc _ _ _).symm
  let T : Fin D.p ⊕ Fin D.q → (epsAt (y ≫ Y.j) ⟶ Y.t.G) := fun i => epsBase χ hχ ≫ t i
  have hval : ∀ i, Z.M.ValAt (y ≫ Y.j) (Sum.elim c₁ c₂ i) (T i) := fun i => by
    let vq : epsAt (R := Y.X.presheaf.stalk q.1) (Y.X.fromSpecStalk q.1) ⟶ Y.t.G :=
      epsBase ψ hψ ≫ MR.pt (e i)
    refine ⟨h, vq, hext q ψ hψ i vq rfl, ?_⟩
    change spMap (dualMap χ) ≫ spMap (dualMap a) ≫ (MR.pt (e i)).left =
      spMap (dualMap (Scheme.stalkClosedPointTo (y ≫ Y.j)).hom) ≫ spMap (dualMap ψ) ≫ (MR.pt (e i)).left
    rw [← Category.assoc, ← Category.assoc, spMap_dual_comp, spMap_dual_comp, hring]
  obtain ⟨hL₁, hL₂⟩ := lieMult_at y σ τ hσ hτ
  obtain ⟨g, b, hb, hS⟩ := h3 q (hfib y h)
  have hin : q.1 ∈ N₁ ⊓ N₂ := hxN hqr
  have same : ∀ (i : Fin D.p ⊕ Fin D.q) (u : epsAt (under y) ⟶ Xo.univ.t.G),
      u.left = spMap (dualMap χ) ≫ (vR i).left → SameVec Y y u (T i) := fun i u hu =>
    hvR i χ u (T i) hu rfl
  refine ⟨⟨hσ, hr, ?_, ?_⟩, fun i => ⟨T (Sum.inl i), hval (Sum.inl i), same _ _ (hv i)⟩,
    fun i => ⟨T (Sum.inr i), hval (Sum.inr i), same _ _ (hw i)⟩⟩
  · exact isEigFrame_of_values Z σ y τ D.p c₁ v (fun i => T (Sum.inl i)) h hO.2.2 hσ hL₁ ⟨g, b, hb, hS τ⟩
      (hf₁ q (hfib y h) hin.1) (fun i => hval (Sum.inl i)) (fun i => same _ _ (hv i))
  · exact isEigFrame_of_values Z σ y _ D.q c₂ w (fun i => T (Sum.inr i)) h hO.2.2 hσ hL₂ ⟨g, b, hb, hS _⟩
      (hf₂ q (hfib y h) hin.2) (fun i => hval (Sum.inr i)) (fun i => same _ _ (hw i))
end GlobalTheory.CompanionTheory.Ar.LocFrames
