-- Prove2me | solution 1 for GlobalTheory.IdemCompare.eval_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:27.879915+00:00
-- url     : https://prove2.me/submissions/84fdeb21-9f61-48ed-9e11-8af8785e75e2

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Theorems.hex_2c.hex_66.Thm_GlobalTheory_IdemCompare_evAt_eq
import Theorems.hex_cc.hex_06.Thm_GlobalTheory_IdemCompare_idemOf_eq_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
open Classical
namespace GlobalTheory.IdemCompare
theorem _root_.solution {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (b : Basis ι ℚ E) (c : Basis κ ℤ (𝓞 E)) (τ : E →+* C) :
    (∀ σ : E →+* C, evAt σ (idemOf b τ) = if σ = τ then 1 else 0) ↔ EvalClaim c τ := by
  rw [idemOf_eq_idem b c τ]
  simp only [evAt_eq]
  constructor
  · intro h
    exact ⟨by rw [h, if_pos rfl], fun σ hσ => by rw [h, if_neg hσ]⟩
  · rintro ⟨h1, h2⟩ σ
    split_ifs with hσ
    · rw [hσ, h1]
    · exact h2 σ hσ
end GlobalTheory.IdemCompare
