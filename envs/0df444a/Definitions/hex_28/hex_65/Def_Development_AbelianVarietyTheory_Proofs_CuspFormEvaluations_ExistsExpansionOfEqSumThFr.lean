-- Prove2me | Definitions.hex_28.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsExpansionOfEqSumThFr
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsExpansionOfEqSumThFr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T12:05:22.543154+00:00
-- url     : https://prove2.me/theorems/2865415c-d269-5d8e-af53-dc3ebd73a12c
-- title:
--   Exists Expansion Of Eq Sum Th Fr
-- statement:
--   Definitions and structural lemmas for Exists Expansion Of Eq Sum Th Fr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsExpansionOfEqSumThFr.lean

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_c8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormPowMulProdTranslConst
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
import Theorems.hex_b2.hex_50.Thm_GlobalTheory_Harm_basePoly_ne_zero
import Theorems.hex_27.hex_e9.Thm_GlobalTheory_HyperbolicCusp_isIso_one
import Theorems.hex_e9.hex_19.Thm_GlobalTheory_ThFr_Gauss_isSympl_bas
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r} {g : ℕ}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
  {q0 : ℕ} (hr : X.p0 + q0 = r) {n : ℕ} {c : X.Ψ → Fin q0 → ℕ} {c' : X.Ψ → Fin X.p0 → ℕ}
variable {J : Type*} (s : Finset J) (t : J → ℂ) (a b : J → Fin n → Fin g → ℝ)
  {P : J → Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)} {Q : Frame X.Ψ r → ℂ}
example : ∃ (c : HyperbolicCusp.flagData.Ψ → Fin 1 → ℕ)
    (c' : HyperbolicCusp.flagData.Ψ → Fin HyperbolicCusp.flagData.p0 → ℕ)
    (P : Harm.Poly ℂ HyperbolicCusp.flagData.Ψ 1 HyperbolicCusp.flagData.p0 (Fin 2)),
    IsSympl _ Gauss.bas ∧ HyperbolicCusp.flagData.IsIso ![1, 1] ∧
      HyperbolicCusp.flagData.p0 + 1 ≤ 2 ∧ (∃ τ, ∃ i : Fin 1, i.val + 1 = 1 ∧ 1 ≤ c τ i) ∧
      P ∈ Harm.rowHighest ℂ c c' ∧ P ≠ 0 := by
  have h : 1 + HyperbolicCusp.flagData.p0 ≤ 2 := (add_comm _ _).trans_le Gauss.hr.le
  obtain ⟨τ⟩ := nonempty_type HyperbolicCusp.flagData
  refine ⟨fun _ _ => 1, fun _ _ => 0, Harm.basePoly ℂ h (fun _ _ => 1) fun _ _ => 0,
    Gauss.isSympl_bas,
    HyperbolicCusp.isIso_one, Gauss.hr.le, ⟨τ, 0, rfl, le_rfl⟩, ?_, Harm.basePoly_ne_zero h _ _⟩
  exact Harm.basePoly_mem_rowHighest h _ _
end
end GlobalTheory.ThFr


