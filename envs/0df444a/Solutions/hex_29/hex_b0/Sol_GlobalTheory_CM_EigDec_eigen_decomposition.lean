-- Prove2me | solution 1 for GlobalTheory.CM.EigDec.eigen_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:27:52.210901+00:00
-- url     : https://prove2.me/submissions/4435101f-bf18-4d47-a291-705f4acc7881

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasisStatement
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLatticesStatement
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Definitions.hex_4a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LieMultIffFinrank
import Definitions.hex_cf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignature
import Theorems.hex_32.hex_41.Thm_GlobalTheory_CM_EigDec_finrank_eigenSub
import Theorems.hex_4f.hex_4b.Thm_GlobalTheory_CM_EigDec_card_half
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_54.hex_78.Thm_GlobalTheory_EigenSplit_isInternal_eigenSub
import Theorems.hex_e2.hex_f4.Thm_GlobalTheory_EigenSplit_isSplitting_iff_isUnit_det
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_af.hex_e6.Thm_GlobalTheory_T_exists_lieRepresentation_eigenLattices
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk


section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
namespace GlobalTheory.CM.EigDec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)
private theorem isSplitting_of_splits {E₁ K₁ : Type} [Field E₁] [NumberField E₁] [Field K₁] [NumberField K₁]
    [Fintype (𝓞 E₁ →+* 𝓞 K₁)] (hs : Splits E₁ K₁) :
    EigenSplit.IsSplitting fun τ : 𝓞 E₁ →+* 𝓞 K₁ => (algebraMap (𝓞 K₁) K₁).comp τ := by
  classical
  have hcard : Fintype.card (𝓞 E₁ →+* 𝓞 K₁) = Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E₁)) := by
    rw [← Nat.card_eq_fintype_card, hs, ← RingOfIntegers.rank E₁, Module.finrank_eq_card_chooseBasisIndex]
  let b := (RingOfIntegers.basis E₁).reindex (Fintype.equivOfCardEq hcard).symm
  rw [EigenSplit.isSplitting_iff_isUnit_det _ b, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  have hinj : Function.Injective fun τ : 𝓞 E₁ →+* 𝓞 K₁ => ((algebraMap (𝓞 K₁) K₁).comp τ).toMonoidHom := by
    intro τ τ' hττ
    apply RingHom.ext
    intro a
    have h1 := congrArg (fun f : 𝓞 E₁ →* K₁ => f a) hττ
    exact FaithfulSMul.algebraMap_injective (𝓞 K₁) K₁ h1
  have hind := (linearIndependent_monoidHom (𝓞 E₁) K₁).comp _ hinj
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro g hg
  apply hind g
  funext x
  have hrow : ∀ i, ∑ τ, g τ * ((algebraMap (𝓞 K₁) K₁).comp τ) (b i) = 0 := by
    intro i
    have := congrFun hg i
    simpa using this
  have hx : ∀ τ : 𝓞 E₁ →+* 𝓞 K₁, ((algebraMap (𝓞 K₁) K₁).comp τ) x =
      ∑ i, ((b.repr x i : ℤ) : K₁) * ((algebraMap (𝓞 K₁) K₁).comp τ) (b i) := by
    intro τ
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, zsmul_eq_mul]
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply,
    MonoidHom.coe_coe]
  show ∑ τ : 𝓞 E₁ →+* 𝓞 K₁, g τ * ((algebraMap (𝓞 K₁) K₁).comp τ) x = 0
  simp only [hx, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have h2 := hrow i
  calc ∑ τ : 𝓞 E₁ →+* 𝓞 K₁, g τ * (((b.repr x i : ℤ) : K₁) * ((algebraMap (𝓞 K₁) K₁).comp τ) (b i))
      = ((b.repr x i : ℤ) : K₁) * ∑ τ, g τ * ((algebraMap (𝓞 K₁) K₁).comp τ) (b i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro τ _
        ring
    _ = 0 := by rw [h2, mul_zero]
end GlobalTheory.CM.EigDec
end

set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.EigDec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)
namespace GlobalTheory.CM.EigDec
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (T : PAT H (Sp (𝓞 K))) (F : GenFib T.pol) (p q : ℕ), Splits E K → HasType H T.t.act ρ p q → ρ ^ 2 = -(H.d : 𝓞 K) → (∀ τ : 𝓞 E →+* 𝓞 K, latRank K (F.eigLat T.t.act τ) = open Classical in if τ H.rt = ρ then p else q) ∧ iSupIndep (fun τ : 𝓞 E →+* 𝓞 K => Submodule.span K (F.eigLat T.t.act τ : Set (Fin F.P₀.g → K))) ∧ ⨆ τ : 𝓞 E →+* 𝓞 K, Submodule.span K (F.eigLat T.t.act τ : Set (Fin F.P₀.g → K)) = ⊤ ∧ T.g = Module.finrank ℚ E / 2 * (p + q) ∧ Nat.card {τ : 𝓞 E →+* 𝓞 K // τ H.rt = ρ} = Module.finrank ℚ E / 2 ∧ Nat.card {τ : 𝓞 E →+* 𝓞 K // τ H.rt = -ρ} = Module.finrank ℚ E / 2 := by
  intro E _ _ _ H K _ _ ρ T F p q hs hT hρ
  classical
  obtain ⟨r, hr, hrl⟩ := GlobalTheory.T.exists_lieRepresentation_eigenLattices K T.pol F (𝓞 E) T.t.act
  have hfin : Finite (𝓞 E →+* 𝓞 K) :=
    Nat.finite_of_card_ne_zero (by rw [hs]; exact (Module.finrank_pos (R := ℚ) (M := E)).ne')
  haveI := Fintype.ofFinite (𝓞 E →+* 𝓞 K)
  have hspan : ∀ τ : 𝓞 E →+* 𝓞 K, Submodule.span K (F.eigLat T.t.act τ : Set (Fin F.P₀.g → K)) =
      EigenSplit.eigenSub r ((algebraMap (𝓞 K) K).comp τ) := by
    intro τ
    ext c
    rw [(hrl τ c).2, EigenSplit.mem_eigenSub]
    simp only [RingHom.coe_comp, Function.comp_apply, algebraMap_smul]
  have hsplit := isSplitting_of_splits (E₁ := E) (K₁ := K) hs
  have hint := EigenSplit.isInternal_eigenSub hsplit r
  have hrank : ∀ τ : 𝓞 E →+* 𝓞 K, Module.finrank K (EigenSplit.eigenSub r ((algebraMap (𝓞 K) K).comp τ)) =
      if τ H.rt = ρ then p else q := by
    intro τ
    have hβ : Function.Injective ((algebraMap K (AlgebraicClosure K)).comp (algebraMap (𝓞 K) K)) :=
      (algebraMap K (AlgebraicClosure K)).injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    obtain ⟨h1, h2⟩ := hT (AlgebraicClosure K) ((algebraMap K (AlgebraicClosure K)).comp (algebraMap (𝓞 K) K)) hβ
      (((algebraMap K (AlgebraicClosure K)).comp (algebraMap (𝓞 K) K)).comp τ)
    have hiff : (((algebraMap K (AlgebraicClosure K)).comp (algebraMap (𝓞 K) K)).comp τ) H.rt =
        ((algebraMap K (AlgebraicClosure K)).comp (algebraMap (𝓞 K) K)) ρ ↔ τ H.rt = ρ := hβ.eq_iff
    split_ifs with hτ
    · exact finrank_eigenSub F T.t.act r hr (algebraMap K (AlgebraicClosure K)) ((algebraMap (𝓞 K) K).comp τ)
        (h1 (hiff.mpr hτ))
    · exact finrank_eigenSub F T.t.act r hr (algebraMap K (AlgebraicClosure K)) ((algebraMap (𝓞 K) K).comp τ)
        (h2 (fun h => hτ (hiff.mp h)))
  have hfun : (fun τ : 𝓞 E →+* 𝓞 K => Submodule.span K (F.eigLat T.t.act τ : Set (Fin F.P₀.g → K))) =
      fun τ => EigenSplit.eigenSub r ((algebraMap (𝓞 K) K).comp τ) := funext hspan
  obtain ⟨hpart, hc1, hc2⟩ := card_half H hs hρ
  have hsum : ∑ τ : 𝓞 E →+* 𝓞 K, (if τ H.rt = ρ then p else q) = Module.finrank ℚ E / 2 * (p + q) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have e1 : (Finset.univ.filter fun τ : 𝓞 E →+* 𝓞 K => τ H.rt = ρ).card = Module.finrank ℚ E / 2 := by
      rw [← hc1, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have e2 : (Finset.univ.filter fun τ : 𝓞 E →+* 𝓞 K => ¬ τ H.rt = ρ).card = Module.finrank ℚ E / 2 := by
      rw [← hc2, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext τ
      simp [hpart τ]
    rw [e1, e2]
    ring
  have hdim : Module.finrank K (Fin F.P₀.g → K) =
      ∑ τ : 𝓞 E →+* 𝓞 K, Module.finrank K (EigenSplit.eigenSub r ((algebraMap (𝓞 K) K).comp τ)) := by
    rw [(EigenSplit.eigenEquiv hsplit r).finrank_eq, Module.finrank_pi_fintype]
  have hg : F.P₀.g = T.g := F.fib.1
  refine ⟨?_, ?_, ?_, ?_, hc1, hc2⟩
  · intro τ
    unfold latRank
    rw [hspan, hrank]
  · rw [hfun]
    exact hint.submodule_iSupIndep
  · rw [hfun]
    exact hint.submodule_iSup_eq_top
  · calc T.g = F.P₀.g := hg.symm
      _ = Module.finrank K (Fin F.P₀.g → K) := (Module.finrank_fin_fun K).symm
      _ = ∑ τ : 𝓞 E →+* 𝓞 K, (if τ H.rt = ρ then p else q) := by
        rw [hdim]
        exact Finset.sum_congr rfl fun τ _ => hrank τ
      _ = Module.finrank ℚ E / 2 * (p + q) := hsum
end GlobalTheory.CM.EigDec
