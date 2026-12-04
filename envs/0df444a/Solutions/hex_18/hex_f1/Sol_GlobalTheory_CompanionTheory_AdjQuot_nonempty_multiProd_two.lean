-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdjQuot.nonempty_multiProd_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:09:56.49808+00:00
-- url     : https://prove2.me/submissions/4047a248-cca8-4b94-8379-ce4ed6547af8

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
import Theorems.hex_fe.hex_b4.Thm_GlobalTheory_CompanionTheory_AdjQuot_nonempty_multiProd_fin_one
import Theorems.hex_d2.hex_21.Thm_GlobalTheory_ProdReorder_eqv_refl
import Theorems.hex_67.hex_5d.Thm_GlobalTheory_ProdReorder_eqv_trans
import Theorems.hex_c8.hex_b2.Thm_GlobalTheory_ProdReorder_multiProd_head
import Theorems.hex_42.hex_8c.Thm_P2M_GlobalTheory_ProdReorder_ind__congr_0e70312b41c7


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
variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  {r t N : ℕ}
namespace GlobalTheory.CompanionTheory.AdjQuot
theorem _root_.solution {d : Fin 2 → ℕ} {X : Fin 2 → Type} [∀ a, AddCommGroup (X a)]
    [∀ a, Module ℂ (X a)] (π : ∀ a, Representation ℂ (GL (Fin (d a)) k) (X a)) (hs : IsSmooth (π 1))
    (hd : ∑ a, d a = N) (e : d 0 + d 1 = N) :
    Nonempty ((multiProd (stdBlocks d hd) π).Equiv (ind₂ (stdSum e) (extTensor (π 0) (π 1)))) := by
  let f : (Σ a : Fin 1, Fin (d a.succ)) ≃ Fin (d 1) :=
    { toFun := fun p => Fin.cast (by rw [Subsingleton.elim p.1 0]; rfl) p.2
      invFun := fun i => ⟨0, i⟩
      left_inv := fun ⟨a, i⟩ => by obtain rfl := Subsingleton.elim a 0; rfl
      right_inv := fun _ => rfl }
  have B := multiProd_head (k := k) (d := d) (X := X) π (stdBlocks _ hd) e f
  have D := nonempty_multiProd_fin_one (d := fun a : Fin 1 => d a.succ) (X := fun a => X a.succ)
    (fun a => π a.succ) hs f
  exact eqv_trans B (ind₂_congr e (eqv_refl (π 0)) D)
end GlobalTheory.CompanionTheory.AdjQuot
