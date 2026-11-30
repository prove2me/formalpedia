-- Prove2me | solution 1 for GlobalTheory.Reg.exists_scharts_of_covers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:50:49.962508+00:00
-- url     : https://prove2.me/submissions/88ca4b60-1940-4418-9778-ff1eb79a1c5b

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_c6.hex_07.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_SCharts
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_9e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsMulEqOfSubfieldClosureEqTop
import Definitions.hex_29.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsExtendOfPowDenom
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_InjectiveAlgebraMapOfDvrOfIsIntegral
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnramifiedExtension
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsValuationSubringLeDominatingOfFractionFiel
import Definitions.hex_62.hex_49.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsNormalChartsOfCoveringCharts
import Theorems.hex_56.hex_02.Thm_GlobalTheory_Reg_NormalCharts_mem_range_iff_vV_nonneg
import Theorems.hex_14.hex_37.Thm_GlobalTheory_Reg_NormalCharts_mem_imageVal
import Theorems.hex_3b.hex_7f.Thm_GlobalTheory_Reg_NormalCharts_exists_corestrict
import Theorems.hex_ce.hex_00.Thm_GlobalTheory_Reg_NormalCharts_evR_generic
import Theorems.hex_32.hex_2a.Thm_GlobalTheory_Reg_NormalCharts_bdry_ne_bot
import Theorems.hex_ec.hex_7f.Thm_GlobalTheory_Reg_NormalCharts_regular_bdry
import Theorems.hex_f7.hex_86.Thm_GlobalTheory_Reg_NormalCharts_chV_point
import Theorems.hex_b9.hex_d1.Thm_GlobalTheory_Reg_NormalCharts_family_chart
import Theorems.hex_49.hex_2b.Thm_GlobalTheory_Reg_NormalCharts_points_chart
import Theorems.hex_34.hex_0c.Thm_GlobalTheory_Reg_NormalCharts_values_of_catches
import Theorems.hex_c6.hex_4e.Thm_GlobalTheory_Reg_NormalCharts_mem_range_of_overLa
import Theorems.hex_59.hex_23.Thm_GlobalTheory_Reg_NormalCharts_sup_ne_top_of_nonunits
import Theorems.hex_78.hex_e0.Thm_GlobalTheory_Reg_NormalCharts_exists_unramified_of_trivial
import Theorems.hex_16.hex_64.Thm_Formalism_L2_Pj_nval_bc
import Theorems.hex_3f.hex_57.Thm_GlobalTheory_BaseChangeComponents_incl_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_47.hex_63.Thm_GlobalTheory_PlaceCompletion_exists_initial_completion
import Theorems.hex_ae.hex_78.Thm_GlobalTheory_exists_normal_charts_over_dvr
import Theorems.hex_a6.hex_30.Thm_GlobalTheory_exists_valuationSubring_le_dominating_of_fractionField
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BaseChangeComponents.incl_tmul



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.PlaceCompletion
open GlobalTheory GlobalTheory.Reg
open NormalCharts
namespace GlobalTheory.Reg
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), EvLaws Xo c → IntDiagUnit Xo c → ∀ (la : HeightOneSpectrum (𝓞 c.F)) (J : Type) [Finite J] (P : J → PChart Xo c (la.valuation c.F).valuationSubring.subtype), Covers P → ∃ S : SCharts Xo c la, S.CovQ ∧ ∀ (m : ℕ) (ws : Fin m → Rul Xo c), (∀ j, (P j).Fam ws) → S.FamW ws := by
  intro E _ _ _ H Dw l Xo c hE hU la J _ P hP
  obtain ⟨T₀, io₀, hov, hfin, hinit⟩ := exists_initial_completion c.F la
  have hβ := mem_range_of_overLa hov
  have hN := fun j => GlobalTheory.exists_normal_charts_over_dvr c.F (P j).Ω T₀.V io₀ (P j).gens (P j).es
    (P j).frac (fun e he => ⟨((P j).es_mem e he).1, Subring.closure_mono (by
      refine Set.union_subset_union_left _ ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨_, hβ a, rfl⟩) ((P j).es_mem e he).2⟩) (P j).sm
  choose J' finJ A acr adom alg α hA hK hg hcov using hN
  refine ⟨{ O := T₀.V
            ioO := io₀
            eO := 1
            overO := hov
            J := Σ j, J' j
            A := fun j => A j.1 j.2
            ft := fun j => (hA j.1 j.2).1
            flat := fun j => (hA j.1 j.2).2.1
            ic := fun j => (hA j.1 j.2).2.2
            ch := fun j f => α j.1 j.2 (evR Xo c f (P j.1).yg)
            Eb := fun j => bdry (P j.1) (α j.1 j.2)
            Eb_ne := fun j => bdry_ne_bot (P j.1) io₀ _ hβ (hK j.1 j.2) (hg j.1 j.2)
            reg := fun j a n f hf => regular_bdry (P j.1) io₀ _ (hK j.1 j.2) (hg j.1 j.2)
              (fun e he => by rw [evR_generic (P j.1) hE hf e he]; exact Subtype.property _)
            pts := fun j V _ _ _ _ _ φ hφ => points_chart (P j.1) io₀ _ hβ (hK j.1 j.2)
              (hg j.1 j.2) hE hfin hov V φ hφ
            cover := ?_ }, ?_, ?_⟩
  · rintro _ ⟨⟨_, T, io, d, ho, y, -, η, -, rfl⟩, rfl⟩
    letI := io.toAlgebra
    have hβT : ∀ a, io ((la.valuation c.F).valuationSubring.subtype a) ∈ imageVal T.V T.Fr :=
      fun a => (mem_imageVal _).2 (mem_range_of_overLa ho a)
    obtain ⟨j, hj⟩ := hP T.Fr (imageVal T.V T.Fr) hβT y.1
    obtain ⟨e, he, ψ, hψK, hψg, hval⟩ := values_of_catches (P j) hE hU T io y _
      (fun x hx => (mem_imageVal _).1 hx) hβT hj
    obtain ⟨g, χ, hloc, hχio, hχg, hϖ⟩ := hinit T io d ho
    have hχg' : ∀ a, χ (algebraMap T₀.V T₀.Fr a) = algebraMap T.V T.Fr (g a) :=
      fun a => RingHom.congr_fun hχg a
    obtain ⟨j', φ, hφW, hφO, hφψ⟩ := hcov j e he T.Fr (imageVal T.V T.Fr) χ ψ
      (fun k => (hψK k).trans (RingHom.congr_fun hχio k).symm)
      (fun a => (mem_imageVal _).2 ⟨g a, (hχg' a).symm⟩) hψg
    obtain ⟨φ', hφ'⟩ := exists_corestrict (V := T.V) φ fun x => (mem_imageVal _).1 (hφW x)
    letI : Algebra T₀.V T.V := g.toAlgebra
    have hc : ∀ a, φ' (algebraMap T₀.V (A j j') a) = g a := fun a =>
      IsFractionRing.injective T.V T.Fr (by rw [hφ', hφO, hχg'])
    obtain ⟨hx, hch⟩ := chV_point (P j) io₀ (α j j') hβ (hK j j') (hg j j') φ' e he ψ
      (fun r x s h => by rw [hφ', hφ']; exact hφψ r x s h)
      (fun a ha h => by
        have := hφ' (algebraMap T₀.V (A j j') a)
        rw [h, map_zero, hφO, eq_comm, map_eq_zero] at this
        exact ha (by simpa using this))
    refine ⟨⟨j, j'⟩, T.V, inferInstance, inferInstance, inferInstance, inferInstance,
      { φ' with commutes' := hc }, io, d, ho, hx, fun ϖ h => ?_, ?_, fun a n f hf => ?_⟩
    · rw [Nat.cast_one, mul_one]; exact hϖ ϖ h
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha hu
      exact ha (hloc.map_nonunit a (by rw [← hc]; exact hu))
    · obtain ⟨r, hr, hv⟩ := hval a n f hf
      change ChV φ' d (α j j' (evR Xo c f (P j).yg)) (nval T.V d (evI y f))
      rw [hr, hv]
      exact hch d r
  · rintro _ ⟨T, io, y, htriv, rfl⟩
    suffices h : ∃ (j : Σ j, J' j) (V : Type) (_ : CommRing V) (_ : IsDomain V)
        (_ : IsDiscreteValuationRing V) (_ : Algebra T₀.V V) (φ : A j.1 j.2 →ₐ[T₀.V] V),
        (∀ ϖ : T₀.V, Irreducible ϖ → Ideal.span {algebraMap T₀.V (A j.1 j.2) ϖ} ⊔
          (IsLocalRing.maximalIdeal V).comap φ.toRingHom ≠ ⊤) ∧
        (∀ ϖ : T₀.V, Irreducible ϖ → IsUnit (algebraMap T₀.V V ϖ)) ∧
        (∃ x ∈ bdry (P j.1) (α j.1 j.2), φ x ≠ 0) ∧
        ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), ∀ f ∈ sec Xo c a n,
          ChV φ.toRingHom 1 (α j.1 j.2 (evR Xo c f (P j.1).yg)) (nval T.V 1 (evI y f)) from h
    obtain ⟨V, _, _, _, i', χ, hv, hι⟩ := exists_unramified_of_trivial io₀ io htriv
    let ι : T₀.Fr →+* FractionRing V := (algebraMap V (FractionRing V)).comp χ
    replace hι : ∀ k, i' (io k) = ι (io₀ k) := hι
    obtain ⟨W, hWle, hWO, hWm⟩ := GlobalTheory.exists_valuationSubring_le_dominating_of_fractionField T₀.V
      T₀.Fr (FractionRing V) ι (imageVal V (FractionRing V))
      (fun x => (mem_imageVal _).2 ⟨χ x, rfl⟩)
    letI := io.toAlgebra
    have hβT : ∀ a, io ((la.valuation c.F).valuationSubring.subtype a) ∈ W.comap i' := fun a => by
      obtain ⟨x, hx⟩ := hβ a
      rw [ValuationSubring.mem_comap, hι, ← hx]
      exact hWO x
    obtain ⟨j, hj⟩ := hP T.Fr (W.comap i') hβT y.1
    obtain ⟨e, he, ψ, hψK, hψg, hval⟩ := values_of_catches (P j) hE hU T io y _
      (fun x hx => by
        have := (mem_range_iff_vV_nonneg _).1 ((mem_imageVal _).1 (hWle hx))
        rw [hv, Nat.cast_one, one_mul] at this
        exact (mem_range_iff_vV_nonneg _).2 this) hβT hj
    obtain ⟨j', φ, hφW, hφO, hφψ⟩ := hcov j e he (FractionRing V) W ι (i'.comp ψ)
      (fun k => by rw [RingHom.comp_apply, hψK, hι]) hWO hψg
    obtain ⟨φ', hφ'⟩ := exists_corestrict (V := V) φ fun x => (mem_imageVal _).1 (hWle (hφW x))
    letI : Algebra T₀.V V := (χ.comp (algebraMap T₀.V T₀.Fr)).toAlgebra
    have hc : ∀ a, φ' (algebraMap T₀.V (A j j') a) = χ (algebraMap T₀.V T₀.Fr a) := fun a =>
      IsFractionRing.injective V (FractionRing V) (by rw [hφ', hφO]; rfl)
    obtain ⟨hx, hch⟩ := chV_point (P j) io₀ (α j j') hβ (hK j j') (hg j j') φ' e he (i'.comp ψ)
      (fun r x s h => by rw [hφ', hφ']; exact hφψ r x s h)
      (fun a ha h => by
        have := hφ' (algebraMap T₀.V (A j j') a)
        rw [h, map_zero, hφO, eq_comm, map_eq_zero] at this
        exact ha (by simpa using this))
    refine ⟨⟨j, j'⟩, V, inferInstance, inferInstance, inferInstance, inferInstance,
      { φ' with commutes' := hc }, fun ϖ h => ?_, fun ϖ h => ?_, hx, fun a n f hf => ?_⟩
    · refine sup_ne_top_of_nonunits φ' W hWle (fun x => by rw [hφ']; exact hφW x) _ ?_
      rw [hφ']
      have := hWm ϖ h.not_isUnit
      rw [← hφO] at this
      exact this
    · refine IsUnit.map χ (IsUnit.mk0 (algebraMap T₀.V T₀.Fr ϖ) ?_)
      simpa using h.ne_zero
    · obtain ⟨r, hr', hv'⟩ := hval a n f hf
      change ChV φ' 1 (α j j' (evR Xo c f (P j).yg)) (nval T.V 1 (evI y f))
      rw [hr', hv', ← nval_bc i' one_pos hv]
      exact hch 1 r
  · intro m ws hws
    choose k hk using fun j : Σ j, J' j =>
      family_chart (P j.1) io₀ (α j.1 j.2) (hK j.1 j.2) (hg j.1 j.2) hβ (hws j.1)
    exact ⟨k, hk⟩
end GlobalTheory.Reg
