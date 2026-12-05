-- Prove2me | solution 1 for GlobalTheory.DetProdCells.cell_first_step
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:46:48.00182+00:00
-- url     : https://prove2.me/submissions/c88ecca0-f7ce-4d22-ab36-79873fe40fa7

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
import Definitions.hex_3a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquivStatement
import Definitions.hex_db.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCellFunctorApplyStatement
import Definitions.hex_88.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationLeft
import Theorems.hex_73.hex_f6.Thm_GlobalTheory_T_first_cell_functor_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.DetProdCells
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {Y : Type} [AddCommGroup Y] [Module ℂ Y]
theorem solution (χ₁ χ₂ : kˣ →* ℂˣ) (h₁ : IsSmoothChar χ₁) (h₂ : IsSmoothChar χ₂) (u v : ℕ)
    (bb : SizeMatrix (Two (Fin (u + 1)) (Fin v)) (Two (Fin 1) (Fin (u + v)))) (hbb : bb = cellFirst u v)
    (σ : Representation ℂ (Levi k (Two (Fin 1) (Fin (u + v)))) Y)
    (hσ : ∀ (f : ∀ i, (Σ j, Fin (bb.1 i j)) ≃ Two (Fin (u + 1)) (Fin v) i)
      (g : ∀ j, (Σ i, Fin (bb.1 i j)) ≃ Two (Fin 1) (Fin (u + v)) j),
      Nonempty (σ.Equiv (cellFunctor f g ((extTensor (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)).comp
        (leviTwo k (Fin (u + 1)) (Fin v)).symm.toMonoidHom)))) :
    Nonempty (Representation.Equiv (σ.comp (leviTwo k (Fin 1) (Fin (u + v))).toMonoidHom)
      (extTensor (detRep (Fin 1) (χ₁ * absPow k (-(u : ℂ) / 2)))
        (prod₂ (detRep (Fin u) (χ₁ * absPow k (1 / 2))) (detRep (Fin v) χ₂)))) := by
  subst hbb
  obtain ⟨f, g, ⟨ψ⟩⟩ := GlobalTheory.T.first_cell_functor_equiv χ₁ χ₂ h₁ h₂ u v
  obtain ⟨φ⟩ := hσ f g
  exact ⟨(compEquiv' φ (leviTwo k (Fin 1) (Fin (u + v))).toMonoidHom).trans ψ⟩
