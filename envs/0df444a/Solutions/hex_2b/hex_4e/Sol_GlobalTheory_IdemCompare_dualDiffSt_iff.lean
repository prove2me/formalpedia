-- Prove2me | solution 1 for GlobalTheory.IdemCompare.dualDiffSt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:03:27.411612+00:00
-- url     : https://prove2.me/submissions/589a4081-67a7-4b7d-a46d-140282846103

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Theorems.hex_ea.hex_64.Thm_GlobalTheory_IdemCompare_integral_iff_ratBasis
import Theorems.hex_dd.hex_86.Thm_GlobalTheory_IdemCompare_different_iff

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
namespace GlobalTheory.IdemCompare
theorem _root_.solution :
    DualDiffSt ↔ ∀ (E : Type) [Field E] [NumberField E] (C : Type) [Field C] [CharZero C]
      [IsAlgClosed C] (ι : Type) [Fintype ι] (b : Basis ι ℤ (𝓞 E)) (τ : E →+* C),
      DifferentClaim b τ := by
  classical
  constructor
  · intro h E _ _ C _ _ _ ι _ b τ
    obtain ⟨h1, h2⟩ := (integral_iff_ratBasis (ratBasis b)).2 ⟨b, rfl⟩
    exact (different_iff b τ).1 (h E ι _ h1 h2)
  · intro h E _ _ ι _ _ b h1 h2
    obtain ⟨c, rfl⟩ := (integral_iff_ratBasis b).1 ⟨h1, h2⟩
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    exact (different_iff c τ).2 (h E ℂ ι c τ)
end GlobalTheory.IdemCompare
