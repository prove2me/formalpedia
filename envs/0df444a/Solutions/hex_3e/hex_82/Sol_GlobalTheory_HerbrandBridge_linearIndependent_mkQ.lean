-- Prove2me | solution 1 for GlobalTheory.HerbrandBridge.linearIndependent_mkQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:48:22.434746+00:00
-- url     : https://prove2.me/submissions/c959fe0c-3348-48f0-8cfc-e2724df8ce02

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandQuotientEigenDetStatement
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAddValuationIntegerRingNormalizedIff
import Definitions.hex_90.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationPreimageIffEvalMemStatement
import Definitions.hex_cc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPolynomialEvalFreeLatticeIffExistsEvalStatement
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalQuotientRingVectorAtPointsInjectiveStatement
import Definitions.hex_46.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenSublatticeFreeLatticeIffEvalStatement
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiltrationOfComponentsMemEigenSpanStatement
import Definitions.hex_18.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieEigenSublatticeIffEvalFlatStatement
import Definitions.hex_27.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDetRelationHerbrandEigenspace
import Theorems.hex_bd.hex_01.Thm_GlobalTheory_IsSaturatedSubmodule_eq_of_le_of_finrank_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
open GlobalTheory GlobalTheory.HerbrandBridge
open GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference (freeLattice unif IsFiltration filSpace eigenSub eigenQuot lie quotMap addVal
  DetRel IsLatticeBasis HasVal)
variable {C : Type} [Field C]
namespace GlobalTheory.HerbrandBridge
theorem _root_.solution {p q : ℕ} (F : Submodule C (Fin (p + q) → C))
    (hF : Module.finrank C F = q) (u : Fin p → Fin (p + q) → C) (m : Fin q → Fin (p + q) → C)
    (hm : ∀ i, m i ∈ F) (hdet : (Matrix.of (Fin.append u m)).det ≠ 0) :
    LinearIndependent C (fun i => F.mkQ (u i)) := by
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hli' : LinearIndependent C (Fin.append u m) := hli
  have hmli : LinearIndependent C m := by
    have := hli'.comp (Fin.natAdd p) (Fin.natAdd_injective q p)
    convert this using 1
    funext i; simp
  have hspan : Submodule.span C (Set.range m) = F := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hm i)
    · rw [finrank_span_eq_card hmli, Fintype.card_fin, hF]
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h1 : ∑ j ∈ s, c j • u j ∈ F := by
    have : F.mkQ (∑ j ∈ s, c j • u j) = 0 := by
      rw [map_sum]; simp only [map_smul]; exact hs
    exact (Submodule.Quotient.mk_eq_zero F).1 this
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at h1
  obtain ⟨d, hd⟩ := h1
  let c' : Fin (p + q) → C := Fin.append (fun j => if j ∈ s then c j else 0) (fun k => - d k)
  have hsum : ∑ k, c' k • Fin.append u m k = 0 := by
    rw [Fin.sum_univ_add]
    simp only [c', Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib]
    rw [hd]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, add_neg_cancel]
  have := (Fintype.linearIndependent_iff.1 hli') c' hsum (Fin.castAdd q i)
  simpa [c', hi] using this
end GlobalTheory.HerbrandBridge
