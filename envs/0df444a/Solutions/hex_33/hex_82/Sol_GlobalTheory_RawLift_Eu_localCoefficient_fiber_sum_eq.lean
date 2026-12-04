-- Prove2me | solution 1 for GlobalTheory.RawLift.Eu.localCoefficient_fiber_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:07:15.214804+00:00
-- url     : https://prove2.me/submissions/8c9ef465-a40a-46b5-9b25-efe44d5a8158

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLevelCosetRepresentativeMemLevel
import Definitions.hex_33.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightTranslateOperatorMulLocalOperatorHasSum
import Theorems.hex_ad.hex_33.Thm_GlobalTheory_RawLift_Eu_finite_mul_liftLevel_mem_finite
import Theorems.hex_2f.hex_52.Thm_GlobalTheory_RawLift_Eu_rightTranslatePairingOperator_hecke_relation
import Theorems.hex_32.hex_75.Thm_GlobalTheory_RawLift_Eu_representative_placeSupportedLevelCoset_rel
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_43.hex_91.Thm_GlobalTheory_RawLift_Model_coef_mul_lev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open Classical
noncomputable section
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.Eu
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 1000000
namespace GlobalTheory.RawLift.Eu
theorem _root_.solution {R : RealDat D A Ks} {i : Fin D.R.m} {t : T} (hTL : TransLaws R i) (hLF : LevFix R i t)
    {μ : Measure (WO (Vc D i) (Wc D i))} {𝓕 : Set (WO (Vc D i) (Wc D i))}
    (hleft : ∀ k ∈ levW R i, ∀ g, coef R i t μ 𝓕 (k * g) = coef R i t μ 𝓕 g)
    {v : HeightOneSpectrum (𝓞 D.host.F)} (hf : IsFinIdem D v (fid D v))
    (C : Quotient (dcSetoid R i v) → Finset (GA D (Wc D i)))
    (hCs : ∀ b, ∀ δ ∈ C b, SuppF (Wc D i) (fid D v) δ)
    (hC : ∀ b, IsCosetRep (Wc D i) {k | k ∈ levW R i ∧ SuppF (Wc D i) (fid D v) k} (rep (Quotient.out b)) (C b))
    {γ : GA D (Wc D i)} (hγ : γ ∈ GfC (Wc D i)) (b : Quotient (dcSetoid R i v)) :
    ∑ δ : ↥(C b), acoef R i t μ 𝓕 v (dcMap C hCs hC ⟨b, δ⟩) • Bop R i (γ * rep (dcMap C hCs hC ⟨b, δ⟩)) =
      ∑ δ : ↥(C b), Bop R i γ * (acoef R i t μ 𝓕 v (dcMap C hCs hC ⟨b, δ⟩) • Bop R i (rep (dcMap C hCs hC ⟨b, δ⟩))) := by
  have key : ∀ δ : ↥(C b), acoef R i t μ 𝓕 v (dcMap C hCs hC ⟨b, δ⟩) = coef R i t μ 𝓕 (rep (Quotient.out b)) ∧
      Bop R i (γ * rep (dcMap C hCs hC ⟨b, δ⟩)) = Bop R i (γ * δ.1) ∧
      Bop R i (rep (dcMap C hCs hC ⟨b, δ⟩)) = Bop R i δ.1 := by
    intro δ
    obtain ⟨k, hk, hrep⟩ : ∃ k ∈ levW R i, rep (dcMap C hCs hC ⟨b, δ⟩) = δ.1 * k := representative_placeSupportedLevelCoset_rel _
    have hδG : δ.1 ∈ GfC (Wc D i) := ((hC b).1 δ.1 δ.2).1
    obtain ⟨k₁, ⟨h1l, -⟩, k₂, ⟨h2l, -⟩, e⟩ := ((hC b).1 δ.1 δ.2).2
    have hrG : rep (dcMap C hCs hC ⟨b, δ⟩) ∈ GfC (Wc D i) := (levelCosetRepresentative_mem_supportedSet _).1
    refine ⟨?_, ?_, ?_⟩
    · unfold acoef
      rw [hrep, Model.coef_mul_lev R i t hLF μ 𝓕 _ _ hk, e, Model.coef_mul_lev R i t hLF μ 𝓕 _ _ h2l]
      exact hleft k₁ h1l _
    · rw [hrep, ← mul_assoc]
      refine finite_mul_liftLevel_mem_finite hTL (mul_mem hγ hδG) hk ?_
      rw [mul_assoc, ← hrep]; exact mul_mem hγ hrG
    · rw [hrep]
      exact finite_mul_liftLevel_mem_finite hTL hδG hk (hrep ▸ hrG)
  have hlast : ∀ δ : ↥(C b), Bop R i γ * (coef R i t μ 𝓕 (rep (Quotient.out b)) • Bop R i δ.1) =
      Bop R i γ * (acoef R i t μ 𝓕 v (dcMap C hCs hC ⟨b, δ⟩) • Bop R i (rep (dcMap C hCs hC ⟨b, δ⟩))) := by
    intro δ
    obtain ⟨h1, -, h2⟩ := key δ
    exact congrArg (Bop R i γ * ·) (congrArg₂ (· • ·) h1.symm h2.symm)
  calc ∑ δ : ↥(C b), acoef R i t μ 𝓕 v (dcMap C hCs hC ⟨b, δ⟩) • Bop R i (γ * rep (dcMap C hCs hC ⟨b, δ⟩))
        = ∑ δ : ↥(C b), coef R i t μ 𝓕 (rep (Quotient.out b)) • Bop R i (γ * δ.1) :=
          Finset.sum_congr rfl (fun δ _ => by rw [(key δ).1, (key δ).2.1])
    _ = coef R i t μ 𝓕 (rep (Quotient.out b)) • ∑ δ ∈ C b, Bop R i (γ * δ) := by
          rw [← Finset.smul_sum, Finset.sum_coe_sort (C b) (fun δ => Bop R i (γ * δ))]
    _ = coef R i t μ 𝓕 (rep (Quotient.out b)) • (Bop R i γ * ∑ δ ∈ C b, Bop R i δ) := by
          rw [rightTranslatePairingOperator_hecke_relation (R := R) hTL hf (α := rep (Quotient.out b)) (levelCosetRepresentative_mem_supportedSet (Quotient.out b)).2 (C b) (hCs b) (hC b) hγ]
    _ = ∑ δ ∈ C b, Bop R i γ * (coef R i t μ 𝓕 (rep (Quotient.out b)) • Bop R i δ) := by
          rw [Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl (fun δ _ => ?_)
          apply ContinuousLinearMap.ext; intro y
          show coef R i t μ 𝓕 (rep (Quotient.out b)) • Bop R i γ (Bop R i δ y) =
            Bop R i γ ((coef R i t μ 𝓕 (rep (Quotient.out b)) • Bop R i δ) y)
          rw [ContinuousLinearMap.smul_apply, map_smul]
    _ = ∑ δ : ↥(C b), Bop R i γ * (coef R i t μ 𝓕 (rep (Quotient.out b)) • Bop R i δ.1) :=
          (Finset.sum_coe_sort (C b) (fun δ => Bop R i γ * (coef R i t μ 𝓕 (rep (Quotient.out b)) • Bop R i δ))).symm
    _ = ∑ δ : ↥(C b), Bop R i γ * (acoef R i t μ 𝓕 v (dcMap C hCs hC ⟨b, δ⟩) • Bop R i (rep (dcMap C hCs hC ⟨b, δ⟩))) := by
          exact Finset.sum_congr rfl (fun δ _ => hlast δ)
end GlobalTheory.RawLift.Eu
