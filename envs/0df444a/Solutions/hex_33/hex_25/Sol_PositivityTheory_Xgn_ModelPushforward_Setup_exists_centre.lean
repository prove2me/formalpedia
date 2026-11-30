-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.Setup.exists_centre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:31:06.677153+00:00
-- url     : https://prove2.me/submissions/79bf6909-cf9d-462a-9a11-9ad175b785e7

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
import Theorems.hex_f2.hex_0b.Thm_PositivityTheory_Xgn_ModelPushforward_dehom_eq
import Theorems.hex_c3.hex_b9.Thm_PositivityTheory_Xgn_ModelPushforward_le_of_forms
import Theorems.hex_aa.hex_7e.Thm_PositivityTheory_Xgn_ModelPushforward_homX
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_1e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDim_isMultiProjPrime_pointIdeal_058978c6cf77
import Theorems.hex_ef.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_aeval_eq_zero_of_mem_938035ac7e4d
import Theorems.hex_5c.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_mem_of_homog_344f22dd36be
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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ModelPushforward
noncomputable section
variable {R : Type} [CommRing R] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {L : Type} [Field L]
  {φ : MRing ι R →+* L} {𝒲 : Set (Ideal (MRing ι R))} {P : Ideal (MRing ι R)}
namespace PositivityTheory.Xgn.ModelPushforward
namespace Setup
theorem _root_.solution (S : Setup φ P 𝒲) (V : ValuationSubring L) (hV : ∀ r, φ (C r) ∈ V) :
    ∃ y, IsMultiProjPrime y ∧ P ≤ y ∧ ∀ F G b, IsMultiHomog F b → IsMultiHomog G b → G ∉ y →
      φ F / φ G ∈ V ∧ (F ∈ y ↔ φ F / φ G ∈ V.nonunits) := by
  have hmax : ∀ k, ∃ i, φ (X ⟨k, i⟩) ≠ 0 ∧
      ∀ j, V.valuation (φ (X ⟨k, j⟩)) ≤ V.valuation (φ (X ⟨k, i⟩)) := by
    intro k
    obtain ⟨i₀, hi₀⟩ := S.mp.relevant k
    obtain ⟨i, -, hmx⟩ := Finset.exists_max_image Finset.univ
      (fun j => V.valuation (φ (X ⟨k, j⟩))) ⟨i₀, Finset.mem_univ _⟩
    refine ⟨i, fun h0 => hi₀ ((S.ker _ _ (homX _)).mp ?_), fun j => hmx j (Finset.mem_univ _)⟩
    have := hmx i₀ (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff] at this
    exact (Valuation.zero_iff _).mp this
  choose c hc hcmax using hmax
  have hchart : ∀ p, dehom φ c p ∈ V := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [dehom, eval₂Hom_C]; exact hV a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      rw [dehom, eval₂Hom_X', ← V.valuation_le_one_iff, map_div₀]
      have h0 : V.valuation (φ (X ⟨v.1, c v.1⟩)) ≠ 0 := by
        rw [Ne, Valuation.zero_iff]; exact hc v.1
      exact (div_le_one₀ (zero_lt_iff.mpr h0)).mpr (hcmax v.1 v.2)
  let χ : MRing ι R →+* V := (dehom φ c).codRestrict V hchart
  have hχ : ∀ p, (χ p : L) = dehom φ c p := fun p => rfl
  let ρ : MRing ι R →+* IsLocalRing.ResidueField V := (IsLocalRing.residue V).comp χ
  let _ : Algebra R (IsLocalRing.ResidueField V) := (ρ.comp C).toAlgebra
  have hρ : ∀ F, aeval (fun v => ρ (X v)) F = ρ F := fun F =>
    RingHom.congr_fun (show (aeval (fun v => ρ (X v))).toRingHom = ρ from
      MvPolynomial.ringHom_ext (fun r => aeval_C _ r) (fun v => aeval_X _ v)) F
  have hyform : ∀ F b, IsMultiHomog F b → (F ∈ pointIdeal R (fun v => ρ (X v)) ↔ ρ F = 0) :=
    fun F b hF => ⟨fun h => hρ F ▸ GenericProjClosureDivisor.aeval_eq_zero_of_mem h,
      fun h => GenericProjClosureDivisor.mem_of_homog hF ((hρ F).trans h)⟩
  have hmon : ∀ b, φ (powMonomial b c) ≠ 0 := fun b => by
    simp only [powMonomial, map_prod, map_pow]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k)
  refine ⟨pointIdeal R (fun v => ρ (X v)),
    GenericProjClosureDim.isMultiProjPrime_pointIdeal _ (fun k => ⟨c k, ?_⟩), ?_, ?_⟩
  · have h1 : χ (X ⟨k, c k⟩) = 1 := by
      apply Subtype.ext
      rw [hχ, dehom, eval₂Hom_X']
      exact div_self (hc k)
    simp only [ρ, RingHom.comp_apply, h1, map_one]
    exact one_ne_zero
  · refine le_of_forms S.mp.multiHomog fun F b hF h => (hyform F b hF).mpr ?_
    have h0 : χ F = 0 := by
      apply Subtype.ext
      rw [hχ, dehom_eq hc hF, (S.ker F b hF).mpr h, zero_div]
      rfl
    simp only [ρ, RingHom.comp_apply, h0, map_zero]
  · intro f g b hf hg hgy
    have hgu : IsUnit (χ g) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      exact fun h => hgy ((hyform g b hg).mpr h)
    have hg0 : (χ g : L) ≠ 0 := fun h => hgu.ne_zero (Subtype.ext h)
    have hquot : φ f / φ g = ((χ f * ↑hgu.unit⁻¹ : V) : L) := by
      have e1 : φ f / φ g = (χ f : L) / (χ g : L) := by
        rw [hχ, hχ, dehom_eq hc hf, dehom_eq hc hg, div_div_div_cancel_right₀ (hmon b)]
      have e2 : (χ g : L) * ((↑hgu.unit⁻¹ : V) : L) = 1 := by
        rw [← Subring.coe_mul, IsUnit.mul_val_inv]; rfl
      rw [e1, div_eq_iff hg0, Subring.coe_mul, mul_assoc, mul_comm _ (χ g : L), e2, mul_one]
    rw [hquot, ValuationSubring.coe_mem_nonunits_iff, ← IsLocalRing.residue_eq_zero_iff, map_mul,
      hyform f b hf]
    refine ⟨Subtype.mem _, ?_⟩
    have hu : IsLocalRing.residue V (↑hgu.unit⁻¹ : V) ≠ 0 :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (Units.isUnit _)
    simp only [ρ, RingHom.comp_apply, mul_eq_zero]
    exact ⟨Or.inl, fun h => h.resolve_right hu⟩
end Setup
end PositivityTheory.Xgn.ModelPushforward
