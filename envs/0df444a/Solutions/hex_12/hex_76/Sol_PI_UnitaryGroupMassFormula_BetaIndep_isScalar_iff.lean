-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaIndep.isScalar_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:32:13.875134+00:00
-- url     : https://prove2.me/submissions/c021c869-a133-40be-bde5-9eb7c2a6abb1

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_79.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaIndependence_YliftLeOrth
import Theorems.hex_ca.hex_a8.Thm_P2M_PI_UnitaryGroupMassFormula_BetaIndep_Ylift__le_orth_af7bd04ce2c7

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaIndep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (F' F'' : LFlag S r T')
  (β₁ β₂ : S.V ≃ₗ[E] S.V)
namespace PI.UnitaryGroupMassFormula.BetaIndep
theorem _root_.solution (H : ∀ v ∈ orth S (Xsp F'), β₁ v - β₂ v ∈ Xsp F'') :
    IsScalar Λ F F' F'' β₁ ↔ IsScalar Λ F F' F'' β₂ := by
  have key : ∀ y1' ∈ Ylift' Λ F F', ∀ y2'' : S.V,
      (y2'' - β₁ y1' ∈ Xsp F'' ↔ y2'' - β₂ y1' ∈ Xsp F'') := by
    intro y1' hy y2''
    have hd := H y1' (Ylift'_le_orth Λ F F' hy)
    constructor
    · intro h
      have e : y2'' - β₂ y1' = (y2'' - β₁ y1') + (β₁ y1' - β₂ y1') := by abel
      rw [e]
      exact add_mem h hd
    · intro h
      have e : y2'' - β₁ y1' = (y2'' - β₂ y1') - (β₁ y1' - β₂ y1') := by abel
      rw [e]
      exact sub_mem h hd
  unfold IsScalar
  constructor
  · intro h y1 hy1 y2 hy2 y1' hy1' y2'' hy2'' hx hb
    exact h y1 hy1 y2 hy2 y1' hy1' y2'' hy2'' hx ((key y1' hy1' y2'').2 hb)
  · intro h y1 hy1 y2 hy2 y1' hy1' y2'' hy2'' hx hb
    exact h y1 hy1 y2 hy2 y1' hy1' y2'' hy2'' hx ((key y1' hy1' y2'').1 hb)
end PI.UnitaryGroupMassFormula.BetaIndep
