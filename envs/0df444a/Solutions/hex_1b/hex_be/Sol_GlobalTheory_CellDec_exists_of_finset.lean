-- Prove2me | solution 1 for GlobalTheory.CellDec.exists_of_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:29:27.078908+00:00
-- url     : https://prove2.me/submissions/0cefae81-4ca7-4774-a1b1-344d1306d1a7

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaCellDecomposition
import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_25.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyDefiniteUnitaryLocalPointMemMaxCompact
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
import Theorems.hex_58.hex_9b.Thm_GlobalTheory_CellDec_compV_finGL_locGL_same
import Theorems.hex_13.hex_c3.Thm_GlobalTheory_CellDec_compV_finGL_locGL_ne
import Theorems.hex_40.hex_9e.Thm_GlobalTheory_CellDec_finGL_locGL_mem_NA
import Theorems.hex_55.hex_29.Thm_GlobalTheory_CellDec_mem_US
import Theorems.hex_3d.hex_9d.Thm_GlobalTheory_CellDec_tl_add
import Theorems.hex_8c.hex_9d.Thm_GlobalTheory_CellDec_tl_zero
import Theorems.hex_00.hex_d2.Thm_GlobalTheory_CellDec_tl_single
import Theorems.hex_a5.hex_1f.Thm_GlobalTheory_CellDec_ord_eq_one_of_isUnifV
import Theorems.hex_3e.hex_d7.Thm_GlobalTheory_CellDec_tl_inv_conj_mem
import Theorems.hex_7c.hex_3f.Thm_Formalism_L2_Col_WmSchw_insert
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_53.hex_52.Thm_GlobalTheory_HeckeEigConj_KO_eq_KGL
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_IwaCell_exists_mem_cell
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CellDec
open Filter
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CellDec
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 E))) (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)
    (hϖ : ∀ v, IsUnifV E v (ϖ v : v.adicCompletion E)) (T : Finset (HeightOneSpectrum (𝓞 E))) :
    ∀ g : GA E n, (∀ w, w ∉ S → w ∉ T → compV E n w g ∈ GlobalTheory.LFun.KGL w n) →
      ∃ l : HeightOneSpectrum (𝓞 E) →₀ (Fin n → ℤ), (∀ v ∈ S, l v = 0) ∧ (tl n ϖ l)⁻¹ * g ∈ C0 E n S := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro g hg
    refine ⟨0, fun _ _ => rfl, 1, one_mem _, g, mem_US.2 fun w hw => hg w hw (Finset.notMem_empty w), ?_⟩
    rw [tl_zero, inv_one, one_mul]
  | insert v T hvT ih =>
    intro g hg
    by_cases hvS : v ∈ S
    · refine ih g fun w hwS hwT => hg w hwS ?_
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => hwS (h ▸ hvS), hwT⟩
    · obtain ⟨a, u, hu, κ, hκ, e⟩ := GlobalTheory.IwaCell.exists_mem_cell (v.adicCompletion E) n (ϖ v) (ord_eq_one_of_isUnifV (hϖ v))
        (compV E n v g)
      rw [GlobalTheory.HeckeEigConj.KO_eq_KGL] at hκ
      set x := finGL E n (locGL E n v u) with hx
      set t := tl n ϖ (Finsupp.single v a) with ht
      have hg' : ∀ w, w ∉ S → w ∉ T → compV E n w ((x * t)⁻¹ * g) ∈ GlobalTheory.LFun.KGL w n := by
        intro w hwS hwT
        rw [map_mul, map_inv, map_mul, hx, ht, tl_single]
        by_cases hw : w = v
        · subst hw
          rw [compV_finGL_locGL_same, compV_finGL_locGL_same, e]
          convert hκ using 1
          group
        · rw [compV_finGL_locGL_ne hw, compV_finGL_locGL_ne hw, one_mul, inv_one, one_mul]
          refine hg w hwS ?_
          rw [Finset.mem_insert, not_or]
          exact ⟨hw, hwT⟩
      obtain ⟨l', hl'S, u', hu', k, hk, e'⟩ := ih _ hg'
      refine ⟨Finsupp.single v a + l', fun w hw => ?_, (tl n ϖ (Finsupp.single v a + l'))⁻¹ * x *
        tl n ϖ (Finsupp.single v a + l') * u', mul_mem (tl_inv_conj_mem ϖ _ (finGL_locGL_mem_NA v hu)) hu', k, hk, ?_⟩
      · rw [Finsupp.add_apply, hl'S w hw, Finsupp.single_apply, if_neg (fun (h : v = w) => hvS (h ▸ hw)), add_zero]
      · have hg2 : g = x * t * (tl n ϖ l' * (u' * k)) := by
          rw [← e', mul_inv_cancel_left, mul_inv_cancel_left]
        rw [hg2, tl_add, ← ht]
        group
end GlobalTheory.CellDec
