-- Prove2me | solution 1 for GlobalTheory.GoodRefine.exists_refine_extIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:38.328555+00:00
-- url     : https://prove2.me/submissions/ebab718e-e1df-4d41-ab9a-f1498a8b5103

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_67.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AdjoinRatiosOfSpanEqTop
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRefinedFlagChartIntegralPointsInOpen
import Theorems.hex_6f.hex_57.Thm_GlobalTheory_GoodRefine_sp_comp
import Theorems.hex_bb.hex_4b.Thm_GlobalTheory_GoodRefine_exists_gens
import Theorems.hex_af.hex_23.Thm_GlobalTheory_GoodRefine_exists_invert
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_df.hex_ff.Thm_Formalism_L2_Pj_frMap_cancel
import Theorems.hex_5c.hex_6b.Thm_Formalism_L2_Pj_frMap_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_lawsFieldsSeparately
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ GlobalTheory.Frames GlobalTheory.Reg GlobalTheory.GoodPts GlobalTheory.GoodTransfer
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.GoodRefine
set_option maxHeartbeats 800000
namespace GlobalTheory.GoodRefine
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] [IsDomain O] [Algebra O c.F] [IsFractionRing O c.F] (Y : Model Xo c (algebraMap O c.F)) (S : Set Y.X) (P : PChart Xo c (algebraMap O c.F)) (T : CDVR) (io : c.F →+* T.Fr), IsOpen S → letI := io.toAlgebra; ∀ (e : P.Ω) (he : e ∈ P.es) (ψ : P.R e →ₐ[c.F] T.Fr) (z : FrPt Xo c T.Fr), (∀ g : P.R e, (g : P.Ω) ∈ P.gens → InV T (ψ g)) → FrMap ψ (P.y e he) z → ExtIn Y S T io z.x → ∃ (P' : PChart Xo c (algebraMap O c.F)) (e' : P'.Ω) (he' : e' ∈ P'.es) (ψ' : P'.R e' →ₐ[c.F] T.Fr), (∀ g : P'.R e', (g : P'.Ω) ∈ P'.gens → InV T (ψ' g)) ∧ FrMap ψ' (P'.y e' he') z ∧ ∀ (T₁ : CDVR) (io₁ : c.F →+* T₁.Fr), (∀ a : O, InV T₁ (io₁ (algebraMap O c.F a))) → letI := io₁.toAlgebra; ∀ (ψ₁ : P'.R e' →ₐ[c.F] T₁.Fr) (z₁ : FrPt Xo c T₁.Fr), (∀ g : P'.R e', (g : P'.Ω) ∈ P'.gens → InV T₁ (ψ₁ g)) → FrMap ψ₁ (P'.y e' he') z₁ → ExtIn Y S T₁ io₁ z₁.x := by
  intro E _ _ _ H Dw l Xo c O _ _ _ _ Y S P T io hS
  letI := io.toAlgebra
  intro e he ψ z hgen hz hext
  classical
  obtain ⟨y', z₀, hz1, hz2, hz3, hz4⟩ := hext
  haveI : IsProper Y.s := by
    obtain ⟨N, i, hi, hs⟩ := Y.proj
    haveI := isProper_str O N
    rw [← hs]; infer_instance
  let zR : Sp (P.R e) ⟶ Xo.XF c := pullback.lift (P.y e he).x (spMap (algebraMap c.F (P.R e)))
    (by rw [(P.y e he).x_over, sp_comp]; rfl)
  have hzR1 : zR ≫ pullback.fst _ _ = (P.y e he).x := pullback.lift_fst _ _ _
  have hzR2 : zR ≫ pullback.snd _ _ = spMap (algebraMap c.F (P.R e)) := pullback.lift_snd _ _ _
  have hb : (zR ≫ Y.j) ≫ Y.s = spMap ((algebraMap c.F (P.R e)).comp (algebraMap O c.F)) := by
    rw [Model.j, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc Y.jQ, Y.jQ_over,
      ← Category.assoc, hzR2, sp_comp]
  have hz0 : spMap ψ.toRingHom ≫ zR = z₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hzR1, hz1, hz.1]
    · rw [Category.assoc, hzR2, hz2, sp_comp]
      exact congrArg spMap (RingHom.ext fun x => ψ.commutes x)
  obtain ⟨g, hg, hcs⟩ := exists_gens Y.s hS (zR ≫ Y.j) _ hb (algebraMap T.V T.Fr) ψ.toRingHom y'
    (by rw [← Category.assoc, hz0, hz3]) hz4
  obtain ⟨R₀, hle, ψ₀, h, hg0, hginv, hsm, hc, hh0, hhinv, hhV, hmin⟩ := exists_invert (V := T.V) (P.R e) g ψ hg
  obtain ⟨cs, hcs1, hcs2⟩ := hcs R₀ (Subalgebra.inclusion hle).toRingHom
    (IsUnit.of_mul_eq_one ⟨_, hginv⟩ (Subtype.ext (mul_inv_cancel₀ hg0)))
  obtain ⟨G, hGdef⟩ : ∃ G : Finset P.Ω, ∀ x, x ∈ G ↔ x ∈ P.gens ∨ ∃ u ∈ insert h cs, (u : P.Ω) = x :=
    ⟨P.gens ∪ (insert h cs).image Subtype.val, fun x => by rw [Finset.mem_union, Finset.mem_image]⟩
  have hG : (P.gens : Set P.Ω) ⊆ G := fun g hg => (hGdef g).2 (Or.inl hg)
  have hGc : ∀ x ∈ insert h cs, (x : P.Ω) ∈ G := fun x hx => (hGdef x).2 (Or.inr ⟨x, hx, rfl⟩)
  have hGh : (h : P.Ω) ∈ G := hGc h (Finset.mem_insert_self _ _)
  obtain ⟨he0, heB⟩ := P.es_mem e he
  let R' : Subalgebra c.F P.Ω := Algebra.adjoin c.F (insert (e * h)⁻¹ (G : Set P.Ω))
  have hGR : ∀ x ∈ G, x ∈ R' := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hi : (e * h)⁻¹ ∈ R' := Algebra.subset_adjoin (Or.inl rfl)
  have heR : e ∈ R' := by
    refine (Subring.closure_le (t := R'.toSubring)).2 ?_ heB
    rintro x (⟨o, rfl⟩ | hx)
    · exact R'.algebraMap_mem _
    · exact hGR _ (hG hx)
  have hle' : P.R e ≤ R' := by
    apply Algebra.adjoin_le
    rintro x (rfl | hx)
    · have : e⁻¹ = h * (e * h)⁻¹ := by field_simp
      rw [this]; exact R'.mul_mem (hGR _ hGh) hi
    · exact hGR _ (hG hx)
  have h0' : R₀ ≤ R' := by
    refine hmin R' hle' (hGR _ hGh) ?_
    have : (h : P.Ω)⁻¹ = e * (e * h)⁻¹ := by field_simp
    rw [this]; exact R'.mul_mem heR hi
  have h'0 : R' ≤ R₀ := by
    apply Algebra.adjoin_le
    rintro x (rfl | hx)
    · rw [mul_inv]
      exact R₀.mul_mem (hle (Algebra.subset_adjoin (Or.inl rfl))) hhinv
    · rcases (hGdef x).1 hx with hx | hx
      · exact hle (Algebra.subset_adjoin (Or.inr hx))
      · obtain ⟨u, -, rfl⟩ := hx
        exact u.2
  have hsm' : Algebra.Smooth c.F R' := le_antisymm h0' h'0 ▸ hsm (P.sm e he)
  obtain ⟨y₁, hy₁⟩ := GlobalTheory.Frames.FramedBaseChange.exists_frMap GlobalTheory.lawsFieldsSeparately.2.1 E H Dw l Xo c _ _
    (Subalgebra.inclusion hle') (P.y e he)
  have k1 : ∀ x : R', (x : P.Ω) ∈ G → InV T ((ψ₀.comp (Subalgebra.inclusion h'0)) x) := by
    intro x hx
    rcases (hGdef _).1 hx with hx' | hx'
    · have e2 := hgen ⟨x, Algebra.subset_adjoin (Or.inr hx')⟩ hx'
      have e3 := DFunLike.congr_fun hc ⟨x, Algebra.subset_adjoin (Or.inr hx')⟩
      rw [← e3] at e2
      exact e2
    · obtain ⟨u, hu, hux⟩ := hx'
      have e1 : Subalgebra.inclusion h'0 x = u := Subtype.ext hux.symm
      change ψ₀ (Subalgebra.inclusion h'0 x) ∈ (algebraMap T.V T.Fr).range
      rw [e1]
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hhV
      · exact hcs1 ψ₀.toRingHom (RingHom.ext fun x => DFunLike.congr_fun hc x) u hu
  have k2 : FrMap (ψ₀.comp (Subalgebra.inclusion h'0)) y₁ z := by
    refine frMap_cancel _ _ _ (Subalgebra.inclusion hle') _ (P.y e he) _ _ hy₁ ?_
    have : (ψ₀.comp (Subalgebra.inclusion h'0)).comp (Subalgebra.inclusion hle') = ψ :=
      AlgHom.ext fun x => DFunLike.congr_fun hc x
    exact this.symm ▸ hz
  have k3 : ∀ (T₁ : CDVR) (io₁ : c.F →+* T₁.Fr), (∀ a : O, InV T₁ (io₁ (algebraMap O c.F a))) →
      letI := io₁.toAlgebra; ∀ (ψ₁ : R' →ₐ[c.F] T₁.Fr) (z₁ : FrPt Xo c T₁.Fr),
      (∀ g : R', (g : P.Ω) ∈ G → InV T₁ (ψ₁ g)) → FrMap ψ₁ y₁ z₁ → ExtIn Y S T₁ io₁ z₁.x := by
    intro T₁ io₁ hO
    letI := io₁.toAlgebra
    intro ψ₁ z₁ h2 hz₁
    have hz₁' := frMap_trans _ _ _ _ _ _ _ _ hy₁ hz₁
    obtain ⟨y₂, hy₂, hr₂⟩ := hcs2 T₁.V T₁.Fr (algebraMap T₁.V T₁.Fr) (IsFractionRing.injective _ _)
      (ψ₁.comp (Subalgebra.inclusion h0')).toRingHom
      (fun o => by
        have e1 := (ψ₁.comp (Subalgebra.inclusion hle')).commutes (algebraMap O c.F o)
        have e2 := hO o
        change algebraMap c.F T₁.Fr _ ∈ (algebraMap T₁.V T₁.Fr).range at e2
        rw [← e1] at e2
        exact e2)
      (fun x hx => h2 (Subalgebra.inclusion h0' x) (hGc x (Finset.mem_insert_of_mem hx)))
    refine ⟨y₂, spMap (ψ₁.comp (Subalgebra.inclusion hle')).toRingHom ≫ zR, ?_, ?_, ?_, hr₂⟩
    · rw [Category.assoc, hzR1]; exact hz₁'.1.symm
    · rw [Category.assoc, hzR2, sp_comp]
      exact congrArg spMap (RingHom.ext fun x => (ψ₁.comp (Subalgebra.inclusion hle')).commutes x)
    · rw [Category.assoc]; exact hy₂
  have hes : ∀ e' ∈ ({e * h} : Finset P.Ω), e' = e * h := fun e' he' => Finset.mem_singleton.1 he'
  let yy : ∀ e' ∈ ({e * h} : Finset P.Ω), FrPt Xo c (Algebra.adjoin c.F (insert e'⁻¹ (G : Set P.Ω))) :=
    fun e' he' => (hes e' he').symm ▸ y₁
  refine ⟨{ Ω := P.Ω
            gens := G
            frac := ?_
            es := {e * h}
            es_ne := Finset.singleton_nonempty _
            es_mem := fun e' he' => ?_
            sm := fun e' he' => ?_
            yg := P.yg
            y := yy
            gen := fun e' he' => ?_
            int := fun e' he' => ?_ }, e * h, Finset.mem_singleton_self _,
            ψ₀.comp (Subalgebra.inclusion h'0), k1, k2, k3⟩
  · rw [eq_top_iff, ← P.frac]
    exact Subfield.closure_mono (Set.union_subset_union_right _ hG)
  · obtain rfl := hes e' he'
    exact ⟨mul_ne_zero he0 hh0, mul_mem (Subring.closure_mono (Set.union_subset_union_right _ hG) heB)
      (Subring.subset_closure (Or.inr hGh))⟩
  · obtain rfl := hes e' he'
    exact hsm'
  · obtain rfl := hes e' he'
    exact frMap_cancel _ _ _ (Subalgebra.inclusion hle') _ (P.y e he) _ _ hy₁ (P.gen e he)
  · obtain rfl := hes e' he'
    intro T₁ io₁
    letI := io₁.toAlgebra
    intro ψ₁ h1 h2 z₁ hz₁
    refine P.int e he T₁ io₁ (ψ₁.comp (Subalgebra.inclusion hle')) h1 (fun g hg => ?_) z₁
      (frMap_trans _ _ _ _ _ _ _ _ hy₁ hz₁)
    exact h2 (Subalgebra.inclusion hle' g) (hG hg)
end GlobalTheory.GoodRefine
