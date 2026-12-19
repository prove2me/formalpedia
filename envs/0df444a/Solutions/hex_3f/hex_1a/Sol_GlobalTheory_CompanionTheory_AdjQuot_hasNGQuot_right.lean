-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdjQuot.hasNGQuot_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T08:34:23.928567+00:00
-- url     : https://prove2.me/submissions/fba2ee58-c0ad-42ad-966b-56f5bbc9e640

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Theorems.hex_1a.hex_90.Thm_GlobalTheory_CompanionTheory_AdjQuot_nontrivial_prodIrr
import Theorems.hex_c0.hex_8d.Thm_P2M_GlobalTheory_CompanionTheory_AdjQuot_HasNGQuot_of_ind__right_e4d48828d6d8
import Theorems.hex_b7.hex_e4.Thm_GlobalTheory_CompanionTheory_AdjQuot_deg_sum_append
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_8a.hex_e6.Thm_GlobalTheory_ProdFlatten_pr_append
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

/- Private copy of GlobalTheory.CompanionTheory.AdjQuot.nonempty_prodIrr_append with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.ProdReorder
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjQuot
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
unseal GlobalTheory.ProdFlatten.one GlobalTheory.ProdFlatten.two GlobalTheory.ProdFlatten.mp GlobalTheory.ProdFlatten.pr GlobalTheory.ProdFlatten.Iso
private abbrev p2mNonemptyProdIrrAppendExact_1 : Prop := ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a b c r t N : ℕ} (x : Fin a → IrrGL k) (y : Fin b → IrrGL k) (z : Fin c → IrrGL k)
    (h : List.ofFn z = List.ofFn x ++ List.ofFn y) (hab : a ≠ 0 ∨ b = 0) (hx : ∑ i, (x i).1 = r)
    (hy : ∑ i, (y i).1 = t) (hz : ∑ i, (z i).1 = N) (e : r + t = N),
    Nonempty ((prodIrr z hz).Equiv (ind₂ (stdSum e) (extTensor (prodIrr x hx) (prodIrr y hy))))

private theorem _root_.GlobalTheory.CompanionTheory.AdjQuot.nonempty_prodIrr_append : p2mNonemptyProdIrrAppendExact_1 := by
  intro k _ _ _ _ a b c r t N x y z h hab hx hy hz e
  exact GlobalTheory.ProdFlatten.pr_append x y z h hab hx hy hz e
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.ProdReorder
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjQuot
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.AdjQuot
theorem _root_.solution (hG : GlobalTheory.BZSeg.GenericProdIff k) {a b c r t N : ℕ} (x : Fin a → IrrGL k)
    (y : Fin b → IrrGL k) (z : Fin c → IrrGL k) (h : List.ofFn z = List.ofFn x ++ List.ofFn y) (ha : a ≠ 0)
    (hx : ∑ i, (x i).1 = r) (hy : ∑ i, (y i).1 = t) (hz : ∑ i, (z i).1 = N) (H : HasNGQuot (prodIrr y hy)) :
    HasNGQuot (prodIrr z hz) := by
  have e : r + t = N := by rw [← hx, ← hy, ← hz]; exact deg_sum_append h
  exact H.of_ind₂_right hG e (isSmooth_prodIrr _ _) (isSmooth_prodIrr x hx) (nontrivial_prodIrr x hx)
    (nonempty_prodIrr_append x y z h (Or.inl ha) hx hy hz e)
end GlobalTheory.CompanionTheory.AdjQuot
/- File-local marks: they keep these theorems out of the premise index written with the .olean, are not exported and change no statement or proof. -/
set_option allowUnsafeReducibility true in
attribute [local instance_reducible] _root_.GlobalTheory.CompanionTheory.AdjQuot.nonempty_prodIrr_append
  _root_.solution
