-- Prove2me | solution 1 for GlobalTheory.IoEx.isLocalValueOfQuotient_add_of_common_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:39:02.847609+00:00
-- url     : https://prove2.me/submissions/8da77d2c-ec63-43dd-b9fc-593957fcf52e

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_55.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOneStatement
import Definitions.hex_24.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponentsStatement
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
import Theorems.hex_ed.hex_5a.Thm_GlobalTheory_IoEx_val_add
import Theorems.hex_a2.hex_f6.Thm_GlobalTheory_IoEx_val_mul
import Theorems.hex_f0.hex_95.Thm_GlobalTheory_IoEx_coeff_algebraMap_mul
import Theorems.hex_b9.hex_9e.Thm_GlobalTheory_IoEx_val_smul
import Theorems.hex_f3.hex_87.Thm_GlobalTheory_IoEx_RS_mono
import Theorems.hex_38.hex_e0.Thm_GlobalTheory_IoEx_coeff_mul_mem
import Theorems.hex_9e.hex_13.Thm_GlobalTheory_IoEx_alg_mem_KT
import Theorems.hex_1a.hex_4b.Thm_GlobalTheory_IoEx_supp_exp
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.IoEx
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
variable [IsAlgClosure ℚ Ω] {X : GlobalTheory.KZ.Tower Ω ε} {A : ValuationSubring Ω} {p : ℕ} [Fact p.Prime]
  {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl] {j : Ω →+* Ωl} {n : ℕ} {ψ : O0 p →+* Ωl} {T : GlobalTheory.K5.Tower p Ωl}
namespace GlobalTheory.IoEx
theorem _root_.solution (hclo : IsClo p Ωl) (hreb : IsReb T n ψ) (hint : ∀ z, z ∈ A ↔ IsInt p (j z))
    (halg : ∀ z, IsAlgZp p (j z)) {y1 y2 a1 b1 a2 b2 : X.K} {κ1 κ2 : Ω} {S1 S2 : Finset Ω}
    {xa1 xb1 xa2 xb2 : Ωl} (hG1 : Good X A p n y1 a1 b1 κ1 S1) (hG2 : Good X A p n y2 a2 b2 κ2 S2)
    (ha1 : IsVal j n ψ (X.exp a1) xa1) (hb1 : IsVal j n ψ (X.exp b1) xb1)
    (ha2 : IsVal j n ψ (X.exp a2) xa2) (hb2 : IsVal j n ψ (X.exp b2) xb2)
    (hxb1 : xb1 ≠ 0) (hxb2 : xb2 ≠ 0) (hl : κ2 / κ1 ∈ A) :
    IsQ X A j n ψ (y1 + y2) (j κ1 * xa1 / xb1 + j κ2 * xa2 / xb2) := by
  classical
  obtain ⟨hκ1, ha1K, hb1K, hr1, hc1⟩ := hG1
  obtain ⟨hκ2, ha2K, hb2K, hr2, hc2⟩ := hG2
  have hκl : κ1 * (κ2 / κ1) = κ2 := by field_simp
  have hκl' : algebraMap Ω X.K κ1 * algebraMap Ω X.K (κ2 / κ1) = algebraMap Ω X.K κ2 := by
    rw [← map_mul, hκl]
  have s1 : S1 ⊆ S1 ∪ S2 ∪ {κ2 / κ1} := Finset.subset_union_left.trans Finset.subset_union_left
  have s2 : S2 ⊆ S1 ∪ S2 ∪ {κ2 / κ1} := Finset.subset_union_right.trans Finset.subset_union_left
  have hlR : κ2 / κ1 ∈ RS A (S1 ∪ S2 ∪ {κ2 / κ1}) :=
    ⟨hl, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  refine ⟨a1 * b2 + algebraMap Ω X.K (κ2 / κ1) * (a2 * b1), b1 * b2, κ1, S1 ∪ S2 ∪ {κ2 / κ1},
    xa1 * xb2 + j (κ2 / κ1) * (xa2 * xb1), xb1 * xb2,
    ⟨hκ1, ?_, mul_mem hb1K hb2K, ?_, fun r => ⟨?_, ?_⟩⟩, ?_, ?_, mul_ne_zero hxb1 hxb2, ?_⟩
  · exact add_mem (mul_mem ha1K hb2K) (mul_mem (alg_mem_KT X _ _) (mul_mem ha2K hb1K))
  · linear_combination b2 * hr1 + b1 * hr2 - (a2 * b1) * hκl'
  · rw [map_add, map_mul, map_mul, AlgHom.commutes, map_mul, HahnSeries.coeff_add, coeff_algebraMap_mul]
    exact add_mem (coeff_mul_mem _ (fun r => RS_mono s1 (hc1 r).1) (fun r => RS_mono s2 (hc2 r).2) r)
      (mul_mem hlR (coeff_mul_mem _ (fun r => RS_mono s2 (hc2 r).1) (fun r => RS_mono s1 (hc1 r).2) r))
  · rw [map_mul]
    exact coeff_mul_mem _ (fun r => RS_mono s1 (hc1 r).2) (fun r => RS_mono s2 (hc2 r).2) r
  · rw [map_add, map_mul, map_mul, AlgHom.commutes, map_mul]
    exact val_add hclo hreb (val_mul hclo hreb (supp_exp ha1K) (supp_exp hb2K) ha1 hb2)
      (val_smul hclo hreb _ ((hint _).1 hl) (halg _)
        (val_mul hclo hreb (supp_exp ha2K) (supp_exp hb1K) ha2 hb1))
  · rw [map_mul]; exact val_mul hclo hreb (supp_exp hb1K) (supp_exp hb2K) hb1 hb2
  · have e : j κ2 = j κ1 * j (κ2 / κ1) := by rw [← map_mul, hκl]
    rw [e]
    field_simp
end GlobalTheory.IoEx
