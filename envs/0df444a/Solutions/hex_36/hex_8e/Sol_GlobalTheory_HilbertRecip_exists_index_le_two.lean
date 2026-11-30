-- Prove2me | solution 1 for GlobalTheory.HilbertRecip.exists_index_le_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:16:19.082523+00:00
-- url     : https://prove2.me/submissions/95d97383-4c6f-423a-a071-5734a2e3e489

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
import Definitions.hex_7b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSquareMulInfinite
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AlmostNormFinDiag
import Definitions.hex_1f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsApproxModLocalSquares
import Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLocalNonnormOfNonsquareAdicCompletion
import Definitions.hex_02.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RelIndexSquaresSUnitsNumberField
import Definitions.hex_4c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitValuationEqOfAdm
import Definitions.hex_24.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdmissibleSupersetFinitePlaces
import Definitions.hex_ce.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSupersetMemSUnits
import Definitions.hex_9f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsQuadraticSqrtExtensionOfNotSquare
import Definitions.hex_50.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsQuadraticSqrtExtensionBasicFacts
import Definitions.hex_35.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsSupUnitsLocalNormsSqrtNeTop
import Definitions.hex_44.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRingHomAdicCompletionUnder
import Definitions.hex_d7.hex_64.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAuxiliaryPlacesSquarePatternsSUnits
import Definitions.hex_97.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsUnionSupLocalSquaresEqTop
import Definitions.hex_a6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareOfSUnitLocalSquareFiniteRealPlaces
import Definitions.hex_18.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitMemGlobalNormOfMemLocalNorms
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_30.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IndexUnitsLocalSquaresFiniteRealPlacesLe
import Definitions.hex_92.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvenCardOfNotLone
import Theorems.hex_7e.hex_e5.Thm_GlobalTheory_HilbertRecip_sqr_le_nrm
import Theorems.hex_15.hex_78.Thm_GlobalTheory_HilbertRecip_mem_nrm_of_sqr
import Theorems.hex_96.hex_69.Thm_GlobalTheory_HilbertRecip_mem_locNorm_iff
import Theorems.hex_2c.hex_37.Thm_GlobalTheory_HilbertRecip_mem_locSq_iff
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_61.hex_2c.Thm_GlobalTheory_QNorm_exists_auxiliary_places
import Theorems.hex_d8.hex_bf.Thm_GlobalTheory_QNorm_index_eq_relIndex_mul_index_sup
import Theorems.hex_17.hex_91.Thm_GlobalTheory_QNorm_index_locSq_le
import Theorems.hex_06.hex_65.Thm_GlobalTheory_QNorm_isSquare_of_mem_locSq
import Theorems.hex_5d.hex_6f.Thm_GlobalTheory_QNorm_mem_sqSub
import Theorems.hex_c9.hex_57.Thm_GlobalTheory_QNorm_mem_sqs_sUnits_of_isSquare
import Theorems.hex_7f.hex_2d.Thm_GlobalTheory_QNorm_relIndex_sqs_sUnits
import Theorems.hex_90.hex_c3.Thm_GlobalTheory_QNorm_sUnits_union_sup_finSq_eq_top
import Theorems.hex_95.hex_bc.Thm_GlobalTheory_QNorm_sqs_le_locSq
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.QNorm GlobalTheory.QuadSymbol.NormIndex
noncomputable section
open GlobalTheory GlobalTheory.HilbertRecip
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertRecip
theorem _root_.solution {δ : Fˣ} (hns : ¬ IsSquare (δ : F))
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : admitted F S) (hδ : δ ∈ sUnits F S) :
    ∃ S', S ⊆ S' ∧ (sUnits F S' ⊔ locNorm F δ S').index ∣ 2 := by
  classical
  obtain ⟨T, hdisj, hcard, hsqT, hpat⟩ := exists_auxiliary_places F δ S hS hδ hns
  refine ⟨S ∪ T, Finset.subset_union_left, ?_⟩
  set U := sUnits F (S ∪ T) with hUeq
  have htop : sUnits F (S ∪ T) ⊔ finSq F T = ⊤ := sUnits_union_sup_finSq_eq_top F S T hS hdisj hpat

  have hrel : (locSq F S).relIndex U = 2 ^ ((S ∪ T).card + Fintype.card (InfinitePlace F)) := by
    rw [← relIndex_sqs_sUnits F (S ∪ T)]
    unfold Subgroup.relIndex
    congr 1
    ext x
    simp only [Subgroup.mem_subgroupOf]
    constructor
    · intro hx
      exact mem_sqs_sUnits_of_isSquare F (S ∪ T) x x.2
        (isSquare_of_mem_locSq F S T hS htop x x.2 hx)
    · intro hx
      exact sqs_le_locSq F U S hx
  obtain ⟨hne, hle⟩ := index_locSq_le F S
  have hsplit := index_eq_relIndex_mul_index_sup U (locSq F S)
  rw [hrel] at hsplit
  have hcardST : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hdisj
  have hpow : (4 : ℕ) ^ (S.card + Fintype.card (InfinitePlace F)) =
      2 ^ ((S ∪ T).card + Fintype.card (InfinitePlace F)) * 2 := by
    rw [hcardST, ← pow_succ, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    omega
  have hX : (U ⊔ locSq F S).index ≤ 2 := by
    have h1 : 2 ^ ((S ∪ T).card + Fintype.card (InfinitePlace F)) * (U ⊔ locSq F S).index ≤
        2 ^ ((S ∪ T).card + Fintype.card (InfinitePlace F)) * 2 := by
      rw [← hsplit, ← hpow]; exact hle
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hX0 : (U ⊔ locSq F S).index ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsplit
    exact hne hsplit

  have hsqnorm : locSq F S ≤ locNorm F (δ : F) (S ∪ T) := by
    intro x hx
    rw [mem_locSq_iff] at hx
    rw [mem_locNorm_iff]
    intro p hp
    rcases p with v | σ
    · have hv : v ∈ S ∪ T := hp
      rcases Finset.mem_union.mp hv with hvS | hvT
      · exact sqr_le_nrm _ _ (hx (.inl v) hvS)
      · exact mem_nrm_of_sqr (p := .inl v) ((GlobalTheory.QNorm.mem_sqSub _ _).mpr (hsqT v hvT)) x
    · exact sqr_le_nrm _ _ (hx (.inr σ) trivial)
  have hdvd : (U ⊔ locNorm F (δ : F) (S ∪ T)).index ∣ (U ⊔ locSq F S).index :=
    Subgroup.index_dvd_of_le (sup_le_sup_left hsqnorm U)
  have hle2 : (U ⊔ locNorm F (δ : F) (S ∪ T)).index ≤ 2 :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hX0) hdvd).trans hX
  have hpos : 0 < (U ⊔ locNorm F (δ : F) (S ∪ T)).index :=
    Nat.pos_of_ne_zero (fun h => hX0 (Nat.eq_zero_of_zero_dvd (h ▸ hdvd)))
  interval_cases h : (U ⊔ locNorm F (δ : F) (S ∪ T)).index <;> simp
end GlobalTheory.HilbertRecip
