-- Prove2me | solution 1 for GlobalTheory.LatCountGauss.card_latCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:29:38.256634+00:00
-- url     : https://prove2.me/submissions/a0ca537d-9b0d-4ddf-a98a-d775540652c4

import Mathlib
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTransferEquiv
import Definitions.hex_8d.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialFormula
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussBinomMulProd
import Definitions.hex_81.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CycOfPrime
import Definitions.hex_4c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardStableLatticeSubgroupsEqGaussianBinomial
import Theorems.hex_a4.hex_6a.Thm_GlobalTheory_LatCountGauss_card_torsion_eq
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_LatCountGauss_card_sub_eq
import Theorems.hex_1d.hex_10.Thm_GlobalTheory_GaussCount_subspaceCount
import Theorems.hex_48.hex_15.Thm_GlobalTheory_SW_Hyper_finrank_fibre
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.LatCountGauss
open GlobalTheory.HeckeCount ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
namespace GlobalTheory.LatCountGauss
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (p : ℕ) (J : Ideal (𝓞 E)), 0 < p → J.IsMaximal → (p : 𝓞 E) ∈ J → ∀ k : ℕ,
    Nat.card (GlobalTheory.HeckeCount.LatCount Dw p J (Ideal.absNorm J ^ k)) =
      GlobalTheory.IndefiniteRowSideFullHecke.GaussianBinomialFormula.gaussBinom (Ideal.absNorm J) (Module.finrank (𝓞 E) Dw.La) k := by
  intro E _ _ _ H Dw p J hp hJ hpJ k
  haveI := Dw.fin
  haveI := Dw.proj
  letI := Ideal.Quotient.field J
  set R := 𝓞 E
  set L := Dw.La
  have hp0 : (p : R) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hspan0 : Ideal.span {(p : R)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hp0
  have hJ0 : J ≠ ⊥ := fun h => hp0 (by rw [h] at hpJ; exact (Submodule.mem_bot R).1 hpJ)
  haveI hfinJ : Finite (R ⧸ J) := (Ideal.absNorm_ne_zero_iff J).1 (fun h => hJ0 (Ideal.absNorm_eq_zero_iff.1 h))
  haveI : Finite (R ⧸ Ideal.span {(p : R)}) :=
    (Ideal.absNorm_ne_zero_iff _).1 (fun h => hspan0 (Ideal.absNorm_eq_zero_iff.1 h))
  have hq : Nat.card (R ⧸ J) = Ideal.absNorm J := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

  haveI hA : Finite (L ⧸ pSub Dw p) := by
    haveI : Finite ((R ⧸ Ideal.span {(p : R)}) ⊗[R] L) := Module.finite_of_finite (R ⧸ Ideal.span {(p : R)})
    exact Finite.of_equiv _ (TensorProduct.quotTensorEquivQuotSMul L (Ideal.span {(p : R)})).toEquiv
  set V := Submodule.torsionBySet R (L ⧸ pSub Dw p) (J : Set R)

  have hc : ∀ x : L ⧸ pSub Dw p, (p : R) • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  obtain ⟨π, hπ⟩ := IsDedekindDomain.exists_sup_span_eq
    (show Ideal.span {(p : R)} ≤ J from (Ideal.span_singleton_le_iff_mem J).2 hpJ) hspan0
  have hle : pSub Dw p ≤ J • (⊤ : Submodule R L) :=
    Submodule.smul_mono_left ((Ideal.span_singleton_le_iff_mem J).2 hpJ)
  have hmap : J • (⊤ : Submodule R (L ⧸ pSub Dw p)) = (J • (⊤ : Submodule R L)).map (pSub Dw p).mkQ := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  have hV : Nat.card V = Ideal.absNorm J ^ Module.finrank R L := by
    rw [card_torsion_eq hπ hc, hmap,
      Nat.card_congr (Submodule.quotientQuotientEquivQuotient _ _ hle).toEquiv,
      ← Nat.card_congr (TensorProduct.quotTensorEquivQuotSMul L J).toEquiv,
      Module.natCard_eq_pow_finrank (K := R ⧸ J), GlobalTheory.SW.Hyper.finrank_fibre R L (R ⧸ J), hq]
  haveI : Finite V := inferInstance
  haveI : Module.Finite (R ⧸ J) V := Module.Finite.of_finite
  have hq2 : 2 ≤ Ideal.absNorm J := by
    rw [← hq]
    haveI : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJ.ne_top
    exact Finite.one_lt_card
  have hinj := Nat.pow_right_injective hq2
  have hdim : Module.finrank (R ⧸ J) V = Module.finrank R L := by
    apply hinj
    show Ideal.absNorm J ^ _ = Ideal.absNorm J ^ _
    rw [← hV, Module.natCard_eq_pow_finrank (K := R ⧸ J), hq]
  rw [Nat.card_congr (latEquiv Dw p J _), card_sub_eq]
  have key : ∀ S : Submodule (R ⧸ J) V, Nat.card S = Ideal.absNorm J ^ k ↔ Module.finrank (R ⧸ J) S = k := by
    intro S
    rw [Module.natCard_eq_pow_finrank (K := R ⧸ J), hq]
    exact hinj.eq_iff
  rw [Nat.card_congr (Equiv.subtypeEquivRight key), GlobalTheory.GaussCount.subspaceCount (R ⧸ J) V k, hq, hdim]
end GlobalTheory.LatCountGauss
