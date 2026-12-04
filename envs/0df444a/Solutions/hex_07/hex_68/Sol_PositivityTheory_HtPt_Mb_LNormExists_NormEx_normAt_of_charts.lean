-- Prove2me | solution 1 for PositivityTheory.HtPt.Mb.LNormExists.NormEx.normAt_of_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:59:32.381351+00:00
-- url     : https://prove2.me/submissions/734c93ac-247b-49f4-affb-607743546ce1

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a6.hex_ea.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GenfibMap
import Definitions.hex_14.hex_7f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FinClosure
import Definitions.hex_c2.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureChartSpanStatement
import Definitions.hex_c2.hex_eb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLMorph
import Definitions.hex_f3.hex_ee.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLNormChart
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_44.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonemptyStatement
import Definitions.hex_a5.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralOverLocalizationScaledStatement
import Definitions.hex_4a.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringIntegralClosureMaxStatement
import Definitions.hex_96.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MaximalIdealMembershipOfLocalStatement
import Definitions.hex_b2.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeMemIffNotUnitLocalizationStatement
import Definitions.hex_16.hex_eb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentreUnique
import Definitions.hex_db.hex_99.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFracExt
import Definitions.hex_05.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFiniteExt
import Definitions.hex_cc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompatStatement
import Definitions.hex_93.hex_17.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLNormExists
import Theorems.hex_88.hex_fe.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_ideal_ext
import Theorems.hex_da.hex_94.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_map_chRing
import Theorems.hex_23.hex_36.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_exists_of_mem_chRing
import Theorems.hex_3d.hex_a0.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_dom_of_eq
import Theorems.hex_c4.hex_28.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_fibre_iff
import Theorems.hex_bf.hex_d7.Thm_PositivityTheory_HtPt_Mb_LNormExists_NormEx_isIntegral_mono
import Theorems.hex_a2.hex_3d.Thm_P2M_PositivityTheory_HtPt_Mb_LNormExists_NormEx_isIntegral_mono__224133aebef2
import Theorems.hex_f3.hex_57.Thm_GlobalTheory_T_local_subring_integral_closure_max
import Theorems.hex_97.hex_e5.Thm_GlobalTheory_T_maximal_ideal_membership_of_local
import Theorems.hex_b5.hex_0f.Thm_GlobalTheory_T_prime_mem_iff_not_unit_localization
import Theorems.hex_5b.hex_8f.Thm_PositivityTheory_HtPt_Ma_prime_pt
import Theorems.hex_43.hex_2f.Thm_PositivityTheory_HtPt_Ma_regat_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LNormExists PositivityTheory.HtPt.Mb.LNormExists.NormEx
variable {o : Type} [CommRing o] {Ω : Type} [Field Ω] [Algebra o Ω] {κ : Type} [Finite κ] {x : κ → Ω}
  (M : PModel o x) (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] [Algebra o Ω'] [IsScalarTower o Ω Ω']
  {κ' : Type} [Finite κ'] {y : κ' → Ω'} (M' : PModel o y) (f : M'.X ⟶ M.X) (e : κ → κ')
local notation "i₀" => algebraMap Ω Ω'
local notation "A₀" => chRing o (fun k => algebraMap Ω Ω' (x k))
namespace PositivityTheory.HtPt.Mb.LNormExists.NormEx
theorem _root_.solution (hD : Dominates M'.ξ M.ξ f (algebraMap Ω Ω'))
    (hy : ∀ c, x c ≠ 0 → y (e c) ≠ 0)
    (hB : ∀ c, x c ≠ 0 → ∀ a : Ω', a ∈ chRing o y (e c) ↔ IsIntegral (chRing o (fun k => algebraMap Ω Ω' (x k)) c) a)
    (hC : ∀ c, x c ≠ 0 → ∀ p' : Cpt M'.ξ, (∀ j, algebraMap Ω Ω' (x j) / algebraMap Ω Ω' (x c) ∈ regAt M'.ξ p') →
      InChart M'.ξ y (e c) p')
    (hN : Flat.NormalCpt M'.ξ) (p : Cpt M.ξ) : NormAt M'.ξ f (algebraMap Ω Ω') p := by
  obtain ⟨c, hp⟩ := M.tie.cover p
  have hc := hp.1
  have hr := PositivityTheory.HtPt.Ma.regat_loc o Ω κ x M c p hp
  have hB1 : ∀ c, x c ≠ 0 → ∀ a : Ω', IsIntegral (A₀ c) a → a ∈ chRing o y (e c) := fun c hc a => (hB c hc a).2
  have hAR : ∀ a ∈ A₀ c, a ∈ (regAt M.ξ p).map i₀ := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := exists_of_mem_chRing x Ω' c a ha
    exact ⟨b, hr.1 b hb, rfl⟩
  have hR : ∀ r ∈ (regAt M.ξ p).map i₀, ∃ u ∈ A₀ c, ∃ v ∈ A₀ c, v ≠ 0 ∧ v⁻¹ ∈ (regAt M.ξ p).map i₀ ∧ r = u / v := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, hu, v, hv, hvu, rfl⟩ := (hr.2 a).1 ha
    exact ⟨i₀ u, map_chRing x Ω' c u hu, i₀ v, map_chRing x Ω' c v hv, (map_ne_zero _).2 hvu.1,
      ⟨v⁻¹, hvu.2.2, map_inv₀ _ _⟩, map_div₀ _ _ _⟩
  have first : ∀ p' : Cpt M'.ξ, f p'.1 = p.1 →
      ∃ (P : Ideal (integralClosure ((regAt M.ξ p).map i₀) Ω').toSubring) (_ : P.IsMaximal),
        regAt M'.ξ p' = (LocalSubring.ofPrime _ P).toSubring ∧
        ∀ t : (integralClosure ((regAt M.ξ p).map i₀) Ω').toSubring,
          t ∈ P ↔ ¬ ((t : Ω') ≠ 0 ∧ (t : Ω')⁻¹ ∈ regAt M'.ξ p') := by
    intro p' hf
    have hl := dom_of_eq hD hf
    have hch := ((fibre_iff M Ω' M' f e hD hB1 hC c p hp p').1 hf).1
    have hr' := PositivityTheory.HtPt.Ma.regat_loc o Ω' κ' y M' (e c) p' hch
    have hRD : (regAt M.ξ p).map i₀ ≤ regAt M'.ξ p' := by
      rintro _ ⟨a, ha, rfl⟩
      exact hl.1 a ha
    refine GlobalTheory.T.local_subring_integral_closure_max ((regAt M.ξ p).map i₀) (regAt M'.ξ p') (chRing o y (e c)).toSubring hRD ?_ ?_ ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩ h0 hinv
      have hu : unitAt M'.ξ p' (i₀ a) := ⟨h0, hl.1 a ha, hinv⟩
      exact ⟨a⁻¹, (hl.2 a ha hu).2.2, map_inv₀ _ _⟩
    · intro t ht
      exact hN p' t (isIntegral_mono' hRD t ht)
    · intro b hb
      exact isIntegral_mono _ _ hAR b ((hB c hc b).1 hb)
    · intro a ha
      obtain ⟨u, hu, v, hv, hvu, rfl⟩ := (hr'.2 a).1 ha
      exact ⟨u, hu, v, hv, hvu.1, hvu.2.2, rfl⟩
  refine ⟨fun p' hf => ?_, fun P hPm => ?_, hD⟩
  · obtain ⟨P, hPm, hD', -⟩ := first p' hf
    exact ⟨P, hPm, hD'⟩
  · have hBT : ∀ b : chRing o y (e c), (b : Ω') ∈ (integralClosure ((regAt M.ξ p).map i₀) Ω').toSubring := fun b =>
      isIntegral_mono _ _ hAR _ ((hB c hc b).1 b.2)
    let ι : chRing o y (e c) →+* (integralClosure ((regAt M.ξ p).map i₀) Ω').toSubring :=
      { toFun := fun b => ⟨b, hBT b⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    obtain ⟨p', ⟨hch, hmem⟩, huniq⟩ := PositivityTheory.HtPt.Ma.prime_pt o Ω' κ' y M' (e c) (hy c hc) (P.comap ι) inferInstance
    have hr' := PositivityTheory.HtPt.Ma.regat_loc o Ω' κ' y M' (e c) p' hch
    have hf : f p'.1 = p.1 := by
      refine (fibre_iff M Ω' M' f e hD hB1 hC c p hp p').2 ⟨hch, fun u hu => ?_⟩
      have hub : i₀ u ∈ chRing o y (e c) := (hB c hc _).2
        (isIntegral_algebraMap (x := (⟨_, map_chRing x Ω' c u hu⟩ : A₀ c)))
      have h1 : ι ⟨i₀ u, hub⟩ ∈ P ↔ ¬ unitAt M'.ξ p' (i₀ u) := hmem ⟨i₀ u, hub⟩
      have h2 := GlobalTheory.T.maximal_ideal_membership_of_local ((regAt M.ξ p).map i₀) P hPm (ι ⟨i₀ u, hub⟩) ⟨u, hr.1 u hu, rfl⟩
      have h3 : unitAt M.ξ p u ↔ (i₀ u ≠ 0 ∧ (i₀ u)⁻¹ ∈ (regAt M.ξ p).map i₀) := by
        refine ⟨fun h => ⟨(map_ne_zero _).2 h.1, ⟨u⁻¹, h.2.2, map_inv₀ _ _⟩⟩, ?_⟩
        rintro ⟨h0, a, ha, e'⟩
        have hu0 : u ≠ 0 := fun h => h0 (by rw [h, map_zero])
        have : a = u⁻¹ := (algebraMap Ω Ω').injective (by rw [map_inv₀]; exact e')
        exact ⟨hu0, hr.1 u hu, this ▸ ha⟩
      rw [h3]
      exact not_iff_not.1 (h2.symm.trans h1)
    obtain ⟨P', hPm', hD', hP'⟩ := first p' hf
    have e' : P = P' := by
      refine ideal_ext (A₀ c) ((regAt M.ξ p).map i₀) hAR hR P P' fun t ht => ?_
      have hb : (t : Ω') ∈ chRing o y (e c) := (hB c hc _).2 ht
      have h1 : t ∈ P ↔ ¬ unitAt M'.ξ p' (t : Ω') := hmem ⟨t, hb⟩
      rw [h1, hP' t]
      exact not_congr ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hr'.1 _ hb, h.2⟩⟩
    subst e'
    refine ⟨p', ⟨hf, hD'⟩, ?_⟩
    rintro p'' ⟨hf'', hD''⟩
    have hch'' := ((fibre_iff M Ω' M' f e hD hB1 hC c p hp p'').1 hf'').1
    have hr'' := PositivityTheory.HtPt.Ma.regat_loc o Ω' κ' y M' (e c) p'' hch''
    refine huniq p'' ⟨hch'', fun u => ?_⟩
    have h := GlobalTheory.T.prime_mem_iff_not_unit_localization _ P inferInstance (ι u)
    rw [← hD''] at h
    refine h.trans (not_congr ⟨fun h => ⟨h.1, hr''.1 _ u.2, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩)
end PositivityTheory.HtPt.Mb.LNormExists.NormEx
