-- Prove2me | solution 1 for GlobalTheory.CellRF.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:34:42.65783+00:00
-- url     : https://prove2.me/submissions/ec054b2f-f6bf-4551-9546-f8cfdb5947fe

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_a8.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorRepEquivNonzero
import Definitions.hex_16.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarActionStatement
import Definitions.hex_3b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationSwapLeft
import Theorems.hex_17.hex_fb.Thm_GlobalTheory_CellRF_cellLemma
import Theorems.hex_86.hex_25.Thm_GlobalTheory_CellRF_scalarLemma
import Theorems.hex_17.hex_9c.Thm_GlobalTheory_CellRF_step_scalar
import Theorems.hex_47.hex_4e.Thm_GlobalTheory_CellRF_isSmooth_rhoM
import Theorems.hex_e7.hex_a1.Thm_GlobalTheory_CellRF_eq_sizeMixed
import Theorems.hex_f9.hex_5d.Thm_GlobalTheory_CellRF_entry_eq_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_57.hex_5c.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_cols
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_rows
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar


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
open GlobalTheory GlobalTheory.CellRF
namespace GlobalTheory.CellRF
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.GeometricLemmaFiltration → ∀ (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → ∀ (u v : ℕ) (e : Fin (u + v) ⊕ Fin 1 ≃ Fin (u + 1 + v)) (ϖ : kˣ), ∃ (N : ℕ) (S : Fin (N + 1) → Subrepresentation (jac₂ e (prod₂ (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)))), Monotone S ∧ S 0 = ⊥ ∧ S (Fin.last N) = ⊤ ∧ ∃ t₀ : Fin N, Nonempty ((subQuot (S t₀.succ) (S t₀.castSucc)).Equiv (extTensor (prod₂ (detRep (Fin u) (χ₁ * absPow k (-(1 / 2)))) (detRep (Fin v) χ₂)) (detRep (Fin 1) (χ₁ * absPow k ((u : ℂ) / 2))))) ∧ ∀ t, t ≠ t₀ → ∀ w ∈ (S t.succ).toSubmodule, jac₂ e (prod₂ (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)) (1, GeneralLinearGroup.scalar (Fin 1) ϖ) w - (((χ₂ * absPow k (((v : ℂ) - 1) / 2)) ϖ : ℂˣ) : ℂ) • w ∈ (S t.castSucc).toSubmodule := by
  intro k _ _ _ _ hG χ₁ χ₂ h₁ h₂ u v e ϖ
  have H := hG k Bool Bool (Fin (u + 1 + v)) (Two (Fin (u + 1)) (Fin v))
    (Two (Fin (u + v)) (Fin 1)) (two (stdSum rfl)) (two e)
  refine H.elim fun N hN => hN.elim fun b hb => ?_
  have hb2 := hb _ _ (isSmooth_rhoM h₁ h₂ (u + 1) v)
  refine hb2.elim fun S hS => ?_
  have hmono := hS.1
  have h0 := hS.2.1
  have hN := hS.2.2.1
  have hcell := hS.2.2.2
  let S' : Fin (N + 1) → Subrepresentation (jac₂ e (prod₂ (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂))) :=
    fun t => ⟨(S t).toSubmodule, fun g _ hv => (S t).apply_mem_toSubmodule _ hv⟩
  refine ⟨N, S', fun a c hac => hmono hac, ?_, ?_, b.symm (sizeMixed u v), ?_, ?_⟩
  · exact Subrepresentation.ext (show (S 0).toSubmodule = ⊥ from congrArg Subrepresentation.toSubmodule h0)
  · exact Subrepresentation.ext (show (S (Fin.last N)).toSubmodule = ⊤ from congrArg Subrepresentation.toSubmodule hN)
  · have h01 : (b (b.symm (sizeMixed u v))).1 false true = 1 := by
      rw [Equiv.apply_symm_apply]; rfl
    refine (cellLemma χ₁ χ₂ h₁ h₂ u v _ h01).elim fun f hf => hf.elim fun g hg => hg.elim fun Φ => ?_
    refine (hcell (b.symm (sizeMixed u v)) f g).elim fun Ψ => ?_
    exact ⟨(LocGL.compEquiv Ψ (leviTwo k (Fin (u + v)) (Fin 1)).toMonoidHom).trans Φ⟩
  · intro t ht w hw
    have hbt : (b t).1 false true = 0 := by
      refine entry_eq_zero _ fun h => ht ?_
      rw [← eq_sizeMixed (b t) h, Equiv.symm_apply_apply]
    refine (hcell t (b t).nonempty_rows.some (b t).nonempty_cols.some).elim fun Ψ => ?_
    exact step_scalar _ (S t.succ) (S t.castSucc) _ Ψ _ _
      (scalarLemma χ₁ χ₂ u v (b t) hbt (b t).nonempty_rows.some (b t).nonempty_cols.some ϖ) w hw
end GlobalTheory.CellRF
