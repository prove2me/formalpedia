-- Prove2me | solution 1 for GlobalTheory.HilbertRecip.not_lone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:10:30.574166+00:00
-- url     : https://prove2.me/submissions/0cfd5b88-e54c-468e-a627-a11a7506c193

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
import Theorems.hex_7e.hex_e5.Thm_GlobalTheory_HilbertRecip_sqr_le_nrm
import Theorems.hex_15.hex_78.Thm_GlobalTheory_HilbertRecip_mem_nrm_of_sqr
import Theorems.hex_25.hex_71.Thm_GlobalTheory_HilbertRecip_mem_sqr_of_isSquare
import Theorems.hex_2c.hex_24.Thm_GlobalTheory_HilbertRecip_hs_comm
import Theorems.hex_71.hex_41.Thm_GlobalTheory_HilbertRecip_hs_mul_right
import Theorems.hex_2c.hex_37.Thm_GlobalTheory_HilbertRecip_mem_locSq_iff
import Theorems.hex_0f.hex_ae.Thm_GlobalTheory_HilbertRecip_finite_over
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_ac.hex_03.Thm_GlobalTheory_HilbertRecip_exists_over
import Theorems.hex_bb.hex_8e.Thm_GlobalTheory_HilbertRecip_mem_nrm_of_not_over
import Theorems.hex_24.hex_e7.Thm_GlobalTheory_HilbertRecip_exists_approx
import Theorems.hex_c6.hex_59.Thm_GlobalTheory_HilbertRecip_exists_single
import Theorems.hex_34.hex_d3.Thm_GlobalTheory_HilbertRecip_prod_hs_of_not_lone
import Theorems.hex_57.hex_a1.Thm_GlobalTheory_HilbertRecip_isSquare_of_sqr
import Theorems.hex_a8.hex_11.Thm_GlobalTheory_HilbertRecip_relIndex_sq_le
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_67.hex_25.Thm_GlobalTheory_QNorm_exists_admissible_superset_finite_places
import Theorems.hex_17.hex_91.Thm_GlobalTheory_QNorm_index_locSq_le
import Theorems.hex_ec.hex_d3.Thm_GlobalTheory_QNorm_mem_sqs_sUnits_iff_isSquare
import Theorems.hex_7f.hex_2d.Thm_GlobalTheory_QNorm_relIndex_sqs_sUnits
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
theorem _root_.solution (p₀ : Place F) : ¬ Lone p₀ := by
  classical
  intro hlone
  obtain ⟨a, b, hab, -⟩ := id hlone
  have hb : b ∉ sqr p₀ := fun h => hab (mem_nrm_of_sqr h a)
  obtain ⟨S₀, hS₀⟩ := exists_over p₀
  obtain ⟨S, hS₀S, hS⟩ := exists_admissible_superset_finite_places F S₀
  have hp₀ : Over S p₀ := hS₀.mono hS₀S
  set N : Finset (Place F) := (finite_over S).toFinset.filter (fun q => ¬ Lone q) with hN
  have hmemN : ∀ q, q ∈ N ↔ Over S q ∧ ¬ Lone q := fun q => by simp [hN]
  set W : Subgroup Fˣ := ⨅ (q : Place F) (_ : Over S q ∧ ¬ Lone q), sqr q with hWdef
  have hmemW : ∀ x, x ∈ W ↔ ∀ q, Over S q → ¬ Lone q → x ∈ sqr q := by
    intro x
    simp only [hWdef, Subgroup.mem_iInf]
    exact ⟨fun h q h1 h2 => h q ⟨h1, h2⟩, fun h q hq => h q hq.1 hq.2⟩
  let B : Fˣ →* Fˣ →* ℤˣ := MonoidHom.mk'
    (fun x => MonoidHom.mk' (fun y => ∏ q ∈ N, hs q x y)
      (fun y y' => by simp only [hs_mul_right, Finset.prod_mul_distrib]))
    (fun x x' => MonoidHom.ext fun y => by
      simp only [MonoidHom.mk'_apply, MonoidHom.mul_apply, hs_mul_left, Finset.prod_mul_distrib])
  have hB : ∀ x y, B x y = ∏ q ∈ N, hs q x y := fun x y => rfl
  have hle : locSq F S ≤ W := fun x hx => (hmemW x).2 fun q hq _ => (mem_locSq_iff.1 hx) q hq
  have hW0 : W.index ≠ 0 := fun h0 =>
    (index_locSq_le F S).1 (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hle))
  have hWB : ∀ x, ∀ w ∈ W, B x w = 1 := by
    intro x w hw
    rw [hB]
    refine Finset.prod_eq_one fun q hq => ?_
    obtain ⟨h1, h2⟩ := (hmemN q).1 hq
    exact hs_eq_one_iff.2 (mem_nrm_of_sqr ((hmemW w).1 hw q h1 h2) x)
  have hker : ∀ x, (∀ y, B x y = 1) → x ∈ W := by
    intro x hx
    rw [hmemW]
    intro q hq hql
    by_contra hxq
    obtain ⟨y, hy1, hy2⟩ := exists_single S hq hxq
    have h1 : ∏ r ∈ N, hs r x y = hs q x y :=
      Finset.prod_eq_single_of_mem q ((hmemN q).2 ⟨hq, hql⟩) fun r hr hrq => by
        rw [hs_comm, hs_eq_one_iff]
        exact sqr_le_nrm r x (hy2 r ((hmemN r).1 hr).1 hrq)
    have h := hx y
    rw [hB, h1, hs_comm, hs_eq_one_iff] at h
    exact hy1 h
  have hU : ∀ x ∈ sUnits F S, ∀ y ∈ sUnits F S, B x y = 1 := by
    intro x hx y hy
    rw [hB]
    refine prod_hs_of_not_lone x y N (fun q hq => ((hmemN q).1 hq).2) fun q hq hxy => (hmemN q).2 ⟨?_, hq⟩
    by_contra hno
    exact hxy (mem_nrm_of_not_over hS hx hy hno)
  have key := relIndex_sq_le B W (sUnits F S) hW0 hWB hker hU
  have hrel : W.relIndex (sUnits F S) = 2 ^ (S.card + Fintype.card (InfinitePlace F)) := by
    rw [← relIndex_sqs_sUnits F S]
    have hsub : W.subgroupOf (sUnits F S) = (sqs (sUnits F S)).subgroupOf (sUnits F S) := by
      ext ⟨x, hx⟩
      simp only [Subgroup.mem_subgroupOf]
      rw [mem_sqs_sUnits_iff_isSquare F S x hx, hmemW]
      exact ⟨fun h => isSquare_of_sqr hS hx h, fun h q _ _ => mem_sqr_of_isSquare q h⟩
    unfold Subgroup.relIndex
    rw [hsub]
  obtain ⟨x, hx⟩ := exists_approx S (fun q => if q = p₀ then b else 1)
  have hxW : x ∈ W := (hmemW x).2 fun q hq hql => by
    have hqp : q ≠ p₀ := fun h => hql (h ▸ hlone)
    have h := hx q hq
    rw [if_neg hqp, mul_one] at h
    exact h
  have hxL : x ∉ locSq F S := by
    intro h
    have h1 := (mem_locSq_iff.1 h) p₀ hp₀
    have h2 := hx p₀ hp₀
    rw [if_pos rfl] at h2
    apply hb
    have he : b = x⁻¹ * (x * b) := by group
    rw [he]
    exact mul_mem (inv_mem h1) h2
  have hrl := Subgroup.relIndex_mul_index hle
  have hr1 : (locSq F S).relIndex W ≠ 1 := fun h => hxL (Subgroup.relIndex_eq_one.1 h hxW)
  have hr0 : (locSq F S).relIndex W ≠ 0 := fun h =>
    (index_locSq_le F S).1 (by rw [← hrl, h, zero_mul])
  have h4 := (index_locSq_le F S).2
  rw [hrel] at key
  have hpow : (2 ^ (S.card + Fintype.card (InfinitePlace F))) ^ 2 =
      4 ^ (S.card + Fintype.card (InfinitePlace F)) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hpow] at key
  have h4pos : 0 < 4 ^ (S.card + Fintype.card (InfinitePlace F)) := by positivity
  have h2W : 2 * W.index ≤ (locSq F S).index := by
    rw [← hrl]; exact Nat.mul_le_mul_right _ (by omega)
  generalize 4 ^ (S.card + Fintype.card (InfinitePlace F)) = m at *
  omega
end GlobalTheory.HilbertRecip
