-- Prove2me | solution 1 for GlobalTheory.EquivAEMeas.aemeasurable_of_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:44:56.075754+00:00
-- url     : https://prove2.me/submissions/d6c89a47-b6ce-49e5-a29c-719980da8552

import Mathlib
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_b3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureIwasawaQuotient
import Definitions.hex_e4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantMeasurableModificationStatement
import Definitions.hex_32.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaQuotientIntegralFormula
import Theorems.hex_98.hex_e2.Thm_GlobalTheory_NAK_exists_eq_smul_map_mulMap_of_right
import Theorems.hex_74.hex_46.Thm_GlobalTheory_T_invariant_measurable_modification
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open MeasureTheory Measure Set Function
open scoped NNReal ENNReal
open GlobalTheory GlobalTheory.EquivAEMeas
namespace GlobalTheory.EquivAEMeas
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (P K : Subgroup G) (μG : Measure G) (μP : Measure P) (μK : Measure K) (δ : P → ℝ≥0) (U : G → ℝ≥0∞),
    IsClosed (P : Set G) → IsCompact (K : Set G) → μG.IsHaarMeasure → μP.IsHaarMeasure → μK.IsHaarMeasure →
    (∀ h : G, μG.map (· * h) = μG) → (∀ p : P, μP.map (· * p) = δ p • μP) →
    (∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k) → Measurable U → (∀ g : G, U g ≠ 0 ∧ U g ≠ ∞) →
    (∀ (p : P) (g : G), U ((p : G) * g) = (δ p : ℝ≥0∞) * U g) → (∀ p : P, (p : G) ∈ K → δ p = 1) →
    ∀ Φ : G → ℝ≥0∞, (∀ (p : P) (g : G), Φ ((p : G) * g) = (δ p : ℝ≥0∞) * Φ g) →
    AEMeasurable (fun k : K => Φ (k : G)) μK → AEMeasurable Φ μG := by
  intro G _ _ _ _ _ _ _ _ P K μG μP μK δ U hP hK hμG hμP hμK hright _hδ hsurj hU hU0 hUeq hδ1 Φ hΦ hΦK
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : LocallyCompactSpace P := hP.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology P := TopologicalSpace.Subtype.secondCountableTopology _
  set M : Subgroup K := P.subgroupOf K with hM
  have hMc : IsClosed (M : Set K) := by
    rw [hM, Subgroup.coe_subgroupOf]; exact hP.preimage continuous_subtype_val
  have hδM : ∀ m ∈ M, ∀ k : K, ∃ p : P, ((m * k : K) : G) = (p : G) * k ∧ δ p = 1 := by
    intro m hm k
    have hm' : ((m : K) : G) ∈ P := Subgroup.mem_subgroupOf.mp hm
    exact ⟨⟨m, hm'⟩, rfl, hδ1 ⟨m, hm'⟩ m.2⟩
  have hφinv : ∀ m ∈ M, ∀ k : K, (fun k : K => Φ (k : G)) (m * k) = (fun k : K => Φ (k : G)) k := by
    intro m hm k
    obtain ⟨p, hp, h1⟩ := hδM m hm k
    simp only [hp, hΦ, h1, ENNReal.coe_one, one_mul]
  have hUinv : ∀ m ∈ M, ∀ k : K, U ((m * k : K) : G) = U k := by
    intro m hm k
    obtain ⟨p, hp, h1⟩ := hδM m hm k
    rw [hp, hUeq, h1, ENNReal.coe_one, one_mul]
  obtain ⟨ψ, N, hψ, hN, hN0, hNinv, hψinv, hφψ⟩ :=
    GlobalTheory.T.invariant_measurable_modification K M μK hMc hμK (fun k : K => Φ (k : G)) hΦK hφinv
  have hex : ∀ g : G, ∃ x : P × K, (x.1 : G) * x.2 = g := fun g => by
    obtain ⟨p, hp, k, hk, rfl⟩ := hsurj g
    exact ⟨(⟨p, hp⟩, ⟨k, hk⟩), rfl⟩
  choose dec hdec using hex
  let R : K → ℝ≥0∞ := fun k => ψ k / U k
  let Φh : G → ℝ≥0∞ := fun g => U g * R (dec g).2
  have hdiff : ∀ (p p' : P) (k k' : K), (p : G) * k = p' * k' → ∃ m ∈ M, k' = m * k := by
    intro p p' k k' h
    refine ⟨k' * k⁻¹, ?_, by simp⟩
    rw [Subgroup.mem_subgroupOf]
    have e : ((k' * k⁻¹ : K) : G) = ((p'⁻¹ * p : P) : G) := by
      push_cast
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h, mul_inv_cancel_right]
    rw [e]; exact (p'⁻¹ * p).2
  have hRinv : ∀ m ∈ M, ∀ k : K, R (m * k) = R k := by
    intro m hm k
    simp only [R, hψinv m hm k, hUinv m hm k]
  have hΦh_mul : ∀ (p : P) (k : K), Φh ((p : G) * k) = U ((p : G) * k) * R k := by
    intro p k
    obtain ⟨m, hm, he⟩ := hdiff p (dec ((p : G) * k)).1 k (dec ((p : G) * k)).2 (hdec _).symm
    simp only [Φh]
    rw [he, hRinv m hm]
  have hRm : Measurable R := hψ.div (hU.comp measurable_subtype_coe)
  have hmm : Measurable (GroundTheory.Automorphic.HaarSK.mulMap P K) :=
    GroundTheory.Automorphic.HaarSK.continuous_mulMap.measurable
  have hsurj' : Surjective (GroundTheory.Automorphic.HaarSK.mulMap P K) := fun g => ⟨dec g, hdec g⟩
  have hcomp : Measurable (Φh ∘ GroundTheory.Automorphic.HaarSK.mulMap P K) := by
    have e : Φh ∘ GroundTheory.Automorphic.HaarSK.mulMap P K = fun x : P × K => U ((x.1 : G) * x.2) * R x.2 := by
      funext x; exact hΦh_mul x.1 x.2
    rw [e]; exact (hU.comp hmm).mul (hRm.comp measurable_snd)
  have : PolishSpace P := GroundTheory.Automorphic.polishSpace_of_locallyCompact
  have : PolishSpace K := GroundTheory.Automorphic.polishSpace_of_locallyCompact
  have hΦhm : Measurable Φh := (hmm.measurable_comp_iff_of_surjective hsurj').mp hcomp
  set S : Set G := GroundTheory.Automorphic.HaarSK.mulMap P K '' (univ ×ˢ N) with hS
  have hpre : GroundTheory.Automorphic.HaarSK.mulMap P K ⁻¹' S = univ ×ˢ N := by
    ext ⟨p, k⟩
    constructor
    · rintro ⟨⟨p', k'⟩, ⟨-, hk'⟩, h⟩
      obtain ⟨m, hm, he⟩ := hdiff p' p k' k h
      refine ⟨trivial, ?_⟩
      show k ∈ N
      rw [he]; exact (hNinv m hm k').2 hk'
    · rintro ⟨-, hk⟩
      exact ⟨(p, k), ⟨trivial, hk⟩, rfl⟩
  have hSm : MeasurableSet S := by
    rw [← hmm.measurableSet_preimage_iff_of_surjective hsurj', hpre]
    exact MeasurableSet.univ.prod hN
  obtain ⟨c, hc⟩ := GlobalTheory.NAK.exists_eq_smul_map_mulMap_of_right P K μG (fun k _ => hright k) hP hK
    hsurj' μP μK
  have hS0 : μG S = 0 := by
    rw [hc, Measure.smul_apply, Measure.map_apply hmm hSm, hpre, Measure.prod_prod, hN0, mul_zero,
      smul_zero]
  have hsub : {g | ¬ Φ g = Φh g} ⊆ S := by
    intro g hg
    by_contra hgS
    apply hg
    have hg' := hdec g
    have hxN : (dec g).2 ∉ N := fun h => hgS ⟨dec g, ⟨trivial, h⟩, hg'⟩
    have e1 : Φ g = δ (dec g).1 * ψ (dec g).2 := by
      have := hφψ (dec g).2 hxN
      rw [← this, ← hΦ, hg']
    have e2 : Φh g = δ (dec g).1 * ψ (dec g).2 := by
      show U g * (ψ (dec g).2 / U (dec g).2) = _
      rw [show U g = δ (dec g).1 * U (dec g).2 by rw [← hUeq, hg'], mul_assoc, ENNReal.mul_div_cancel (hU0 _).1 (hU0 _).2]
    rw [e1, e2]
  exact ⟨Φh, hΦhm, ae_iff.2 (measure_mono_null hsub hS0)⟩
end GlobalTheory.EquivAEMeas
