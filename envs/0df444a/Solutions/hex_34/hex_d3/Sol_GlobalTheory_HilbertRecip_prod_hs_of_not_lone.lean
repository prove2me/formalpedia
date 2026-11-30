-- Prove2me | solution 1 for GlobalTheory.HilbertRecip.prod_hs_of_not_lone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:57:37.994126+00:00
-- url     : https://prove2.me/submissions/22114896-6816-493a-9a5d-c7ead34161e0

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
import Theorems.hex_bf.hex_f1.Thm_GlobalTheory_HilbertRecip_hs_eq_one_iff
import Theorems.hex_b8.hex_06.Thm_GlobalTheory_HilbertRecip_hs_eq_neg_one_iff
import Theorems.hex_15.hex_78.Thm_GlobalTheory_HilbertRecip_mem_nrm_of_sqr
import Theorems.hex_dd.hex_53.Thm_GlobalTheory_HilbertRecip_finite_not_mem_nrm
import Theorems.hex_c2.hex_00.Thm_GlobalTheory_HilbertRecip_hs_prod
import Theorems.hex_79.hex_16.Thm_GlobalTheory_HilbertRecip_even_card_of_not_lone
import Theorems.hex_44.hex_59.Thm_GlobalTheory_HilbertRecip_exists_lone_family
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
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
theorem _root_.solution (a b : Fˣ) (T : Finset (Place F)) (hT : ∀ p ∈ T, ¬ Lone p)
    (hT' : ∀ p, ¬ Lone p → a ∉ nrm p b → p ∈ T) : ∏ p ∈ T, hs p a b = 1 := by
  classical
  obtain ⟨c, hc⟩ := exists_lone_family (F := F) b
  have hfin : {p : Place F | a ∉ nrm p b ∧ Lone p}.Finite :=
    (finite_not_mem_nrm a b).subset fun p hp => hp.1
  have hΛ : ∀ p, p ∈ hfin.toFinset ↔ a ∉ nrm p b ∧ Lone p := fun p => by simp
  have hbΛ : ∀ p ∈ hfin.toFinset, b ∉ sqr p := fun p hp hb' =>
    ((hΛ p).1 hp).1 (mem_nrm_of_sqr hb' a)
  have hP := fun q => hs_prod hfin.toFinset c q b
    (fun hq => (hc q ((hΛ q).1 hq).2 (hbΛ q hq)).1)
    (fun p hp hpq => (hc p ((hΛ p).1 hp).2 (hbΛ p hp)).2 q (Ne.symm hpq))
  have hlone : ∀ q, Lone q → a * ∏ p ∈ hfin.toFinset, c p ∈ nrm q b := by
    intro q hq
    have h := hP q
    rw [← hs_eq_one_iff, hs_mul_left]
    by_cases hqΛ : q ∈ hfin.toFinset
    · rw [if_pos hqΛ] at h
      rw [h, hs_eq_neg_one_iff.2 ((hΛ q).1 hqΛ).1]
      simp
    · rw [if_neg hqΛ] at h
      have ha : a ∈ nrm q b := by
        by_contra ha
        exact hqΛ ((hΛ q).2 ⟨ha, hq⟩)
      rw [h, hs_eq_one_iff.2 ha]
      simp
  have hnl : ∀ q, ¬ Lone q → hs q (a * ∏ p ∈ hfin.toFinset, c p) b = hs q a b := by
    intro q hq
    have h := hP q
    have hqΛ : q ∉ hfin.toFinset := fun h' => hq ((hΛ q).1 h').2
    rw [if_neg hqΛ] at h
    rw [hs_mul_left, h, mul_one]
  have hfin' := finite_not_mem_nrm (a * ∏ p ∈ hfin.toFinset, c p) b
  have hL' : ∀ p, p ∈ hfin'.toFinset ↔ a * ∏ p ∈ hfin.toFinset, c p ∉ nrm p b :=
    fun p => by simp
  have hl' : ∀ p ∈ hfin'.toFinset, ¬ Lone p := fun p hp hlp => (hL' p).1 hp (hlone p hlp)
  have hsub : hfin'.toFinset ⊆ T := by
    intro p hp
    have hpl := hl' p hp
    refine hT' p hpl ?_
    rw [← hs_eq_neg_one_iff, ← hnl p hpl, hs_eq_neg_one_iff]
    exact (hL' p).1 hp
  calc ∏ p ∈ T, hs p a b = ∏ p ∈ T, hs p (a * ∏ p ∈ hfin.toFinset, c p) b :=
        Finset.prod_congr rfl fun p hp => (hnl p (hT p hp)).symm
    _ = ∏ p ∈ hfin'.toFinset, hs p (a * ∏ p ∈ hfin.toFinset, c p) b :=
        (Finset.prod_subset hsub fun p _ hp =>
          hs_eq_one_iff.2 (by by_contra h; exact hp ((hL' p).2 h))).symm
    _ = ∏ p ∈ hfin'.toFinset, (-1 : ℤˣ) :=
        Finset.prod_congr rfl fun p hp => hs_eq_neg_one_iff.2 ((hL' p).1 hp)
    _ = 1 := by
        rw [Finset.prod_const]
        exact (even_card_of_not_lone hfin'.toFinset hL' hl').neg_one_pow
end GlobalTheory.HilbertRecip
