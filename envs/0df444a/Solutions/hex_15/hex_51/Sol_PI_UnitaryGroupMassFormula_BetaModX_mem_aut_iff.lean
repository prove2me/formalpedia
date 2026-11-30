-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaModX.mem_aut_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:37:11.324092+00:00
-- url     : https://prove2.me/submissions/9f094e47-69bb-4c43-9bed-5569a8ea71b1

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.BetaModX
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {β : S.V ≃ₗ[E] S.V} (h : IsAutLam S Λ β) (x : S.V) :
    β x ∈ Λ ↔ x ∈ Λ := by
  have h2 := h.2
  unfold Formalism.HermitianLatticesTheory.gmap at h2
  constructor
  · intro hx
    rw [← h2] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = x := β.injective hyx
    rw [← this]; exact hy
  · intro hx
    rw [← h2]
    exact ⟨x, hx, rfl⟩
end PI.UnitaryGroupMassFormula.BetaModX
