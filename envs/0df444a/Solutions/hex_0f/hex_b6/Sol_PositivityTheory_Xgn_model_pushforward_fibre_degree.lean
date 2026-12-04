-- Prove2me | solution 1 for PositivityTheory.Xgn.model_pushforward_fibre_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:32:05.244628+00:00
-- url     : https://prove2.me/submissions/80026b6a-cf89-490a-a708-6ceef0d23dbe

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
import Definitions.hex_85.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_0d.hex_25.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSDivcyclehomloc
import Definitions.hex_7e.hex_1d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
import Theorems.hex_c3.hex_b9.Thm_PositivityTheory_Xgn_ModelPushforward_le_of_forms
import Theorems.hex_aa.hex_7e.Thm_PositivityTheory_Xgn_ModelPushforward_homX
import Theorems.hex_a0.hex_b7.Thm_PositivityTheory_Xgn_ModelPushforward_Proj_ffield_le
import Theorems.hex_97.hex_1c.Thm_PositivityTheory_Xgn_ModelPushforward_ffield_aeval
import Theorems.hex_b9.hex_0e.Thm_PositivityTheory_Xgn_ModelPushforward_proj_rr
import Theorems.hex_ee.hex_49.Thm_PositivityTheory_Xgn_ModelPushforward_push
import Theorems.hex_97.hex_a1.Thm_PositivityTheory_Xgn_ModelPushforward_pullDeg_eq
import Theorems.hex_d2.hex_b1.Thm_PositivityTheory_Xgn_ModelPushforward_vNumL_map
import Theorems.hex_a0.hex_b7.Thm_PositivityTheory_Xgn_ModelPushforward_form_mem_point
import Theorems.hex_3f.hex_7c.Thm_PositivityTheory_Xgn_ModelPushforward_adjoin_rank
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (ϖ : O), Irreducible ϖ → ∀ d : ℕ, IsModelOver (pointIdeal O x) d → ∀ (Ω₁ : Type) [Field Ω₁] [Algebra O Ω₁] [Algebra Ω Ω₁] [IsScalarTower O Ω Ω₁] (K' : Type) [Fintype K'] [DecidableEq K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (z : (Σ k, ι' k) → Ω₁), IsModelOver (pointIdeal O (bcCoord x z)) d → ∀ (c : K → ℕ) (f : MRing ι O), IsMultiHomog f c → f ∉ (pointIdeal O x) → ∀ l : List (K → ℤ), l.length = d → (open Classical in cycEval (fun W => if (C ϖ : MRing (Sum.elim ι ι') O) ∈ W then vNumL W (l.map (pullDeg (K' := K'))) else 0) (divCycle (pointIdeal O (bcCoord x z)) (rename (liftVar ι') f))) = (modelDeg O x z : ℤ) * (open Classical in cycEval (fun W => if (C ϖ : MRing ι O) ∈ W then vNumL W l else 0) (divCycle (pointIdeal O x) f)) := by
  intro O _ _ _ Ω _ _ K _ _ ι _ x ϖ hϖ d hP Ω₁ _ _ _ _ K' _ _ ι' _ z hP' c f hf hfP l hl
  subst hl
  let j : K ↪ K ⊕ K' := Function.Embedding.inl
  let r : MRing ι O →+* MRing (Sum.elim ι ι') O := PositivityTheory.Xgn.ModelPushforward.rr j (Sum.elim ι ι') O
  have hr : PositivityTheory.Xgn.ModelPushforward.Proj r := PositivityTheory.Xgn.ModelPushforward.proj_rr j (Sum.elim ι ι') O
  let φ : MRing (Sum.elim ι ι') O →+* Ω₁ := (aeval (bcCoord x z) : _ →ₐ[O] Ω₁).toRingHom
  have hφ : ∀ F b, IsMultiHomog F b → (φ F = 0 ↔ F ∈ pointIdeal O (bcCoord x z)) :=
    PositivityTheory.Xgn.ModelPushforward.form_mem_point _
  have hcomp : φ.comp r = (aeval (fun p => algebraMap Ω Ω₁ (x p)) : MRing ι O →ₐ[O] Ω₁).toRingHom :=
    RingHom.ext fun F => aeval_rename (k := liftVar ι') (g := bcCoord x z) (p := F)
  have hval : ∀ F, φ (r F) = algebraMap Ω Ω₁ (aeval x F) := fun F =>
    (RingHom.congr_fun hcomp F).trans (MvPolynomial.aeval_algebraMap_apply Ω₁ x F)
  have hcm : (pointIdeal O (bcCoord x z)).comap r = pointIdeal O x := by
    obtain ⟨τ, hτ⟩ := hr.hom
    have key : ∀ F b, IsMultiHomog F b →
        (F ∈ (pointIdeal O (bcCoord x z)).comap r ↔ F ∈ pointIdeal O x) := fun F b hF => by
      rw [Ideal.mem_comap, ← hφ _ _ (hτ F b hF), hval, map_eq_zero,
        PositivityTheory.Xgn.ModelPushforward.form_mem_point x F b hF]
    exact le_antisymm
      (PositivityTheory.Xgn.ModelPushforward.le_of_forms (hr.comap _ hP'.multiProj).multiHomog
        fun F b hF h => (key F b hF).mp h)
      (PositivityTheory.Xgn.ModelPushforward.le_of_forms hP.multiProj.multiHomog fun F b hF h => (key F b hF).mpr h)
  have hnz' : ∀ k, ∃ i, bcCoord x z ⟨k, i⟩ ≠ 0 := fun k =>
    (hP'.multiProj.relevant k).imp fun i hi h => hi
      ((PositivityTheory.Xgn.ModelPushforward.form_mem_point _ _ _ (PositivityTheory.Xgn.ModelPushforward.homX _)).mp
        ((aeval_X _ _).trans h))
  have hdeg : (PositivityTheory.Xgn.ModelPushforward.ffield (φ.comp r)).relfinrank (PositivityTheory.Xgn.ModelPushforward.ffield φ) =
      modelDeg O x z := by
    have hle := hr.ffield_le (φ := φ)
    have e1 : PositivityTheory.Xgn.ModelPushforward.ffield (φ.comp r) = fnField O (fun p => algebraMap Ω Ω₁ (x p)) := by
      rw [hcomp]
      exact PositivityTheory.Xgn.ModelPushforward.ffield_aeval _ (fun k => hnz' (Sum.inl k))
    have e2 : PositivityTheory.Xgn.ModelPushforward.ffield φ = fnField O (bcCoord x z) :=
      PositivityTheory.Xgn.ModelPushforward.ffield_aeval _ hnz'
    rw [e1, e2] at hle ⊢
    exact PositivityTheory.Xgn.ModelPushforward.adjoin_rank hle
  have hP₀ : IsModelOver ((pointIdeal O (bcCoord x z)).comap r) l.length := hcm ▸ hP
  have hf₀ : f ∉ (pointIdeal O (bcCoord x z)).comap r := hcm ▸ hfP
  have main := PositivityTheory.Xgn.ModelPushforward.push (j := j) (ι' := Sum.elim ι ι') (f := f) (c := c) hϖ hP' hP₀
    hf hf₀ φ hφ l.get
  rw [← hdeg, ← hcm]
  simp only [PositivityTheory.Xgn.ModelPushforward.vNumL_map, PositivityTheory.Xgn.ModelPushforward.pullDeg_eq]
  exact main
end PositivityTheory.Xgn
