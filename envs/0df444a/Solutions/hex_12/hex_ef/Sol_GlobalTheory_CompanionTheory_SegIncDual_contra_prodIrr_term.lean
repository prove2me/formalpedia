-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SegIncDual.contra_prodIrr_term
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:34:31.499799+00:00
-- url     : https://prove2.me/submissions/5e242281-faac-4289-b641-4541ca3aeea1

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_7d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducible
import Definitions.hex_a8.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassCuspidal
import Definitions.hex_2e.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNeg
import Definitions.hex_84.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentDualPrecedesIff
import Definitions.hex_91.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientSegmentProductEquiv
import Theorems.hex_06.hex_10.Thm_GlobalTheory_CompanionTheory_ContraProd_contra_prodIrr
import Theorems.hex_09.hex_88.Thm_GlobalTheory_CompanionTheory_DualCusp_dualCl_isCusp
import Theorems.hex_3f.hex_88.Thm_GlobalTheory_CompanionTheory_SegDualPrec_len_segDual
import Theorems.hex_33.hex_d7.Thm_GlobalTheory_CompanionTheory_SegIncDual_dualCl_term
import Theorems.hex_12.hex_f3.Thm_GlobalTheory_CompanionTheory_SegIncDual_exists_equiv_prodIrr_of_cast
import Theorems.hex_ed.hex_a6.Thm_GlobalTheory_CompanionTheory_SegIncDual_nonempty_contra_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegIncDual
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (Δ : Segment k) {N : ℕ}
    (hd : ∑ a, (Δ.term a).1 = N), ∃ hd' : ∑ a, (dec (segDual Δ) a).1 = N,
      Nonempty ((contra (prodIrr Δ.term hd)).Equiv (prodIrr (dec (segDual Δ)) hd')) := by
  intro k _ _ _ _ hA Δ N hd
  have hl : Δ.len = (segDual Δ).len :=
    (GlobalTheory.CompanionTheory.SegDualPrec.len_segDual (fun x hx => (GlobalTheory.CompanionTheory.DualCusp.dualCl_isCusp hA x hx).1) Δ).symm
  have H := @GlobalTheory.CompanionTheory.ContraProd.contra_prodIrr k _ _ _ _ hA Δ.len N Δ.term hd
  obtain ⟨hd₁, H₁⟩ := H
  have H' := exists_equiv_prodIrr_of_cast hl (fun a => dualCl (Δ.term a)) (dec (segDual Δ))
    (dualCl_term hA Δ hl) hd₁
  obtain ⟨hd₂, H₂⟩ := H'
  exact ⟨hd₂, nonempty_contra_trans H₁ H₂⟩
