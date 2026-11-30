-- Prove2me | Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T14:33:47.79024+00:00
-- url     : https://prove2.me/theorems/7b41ead9-0084-5bc7-9750-15d362cac0ae
-- title:
--   Frob Translate Le
-- statement:
--   Definitions and structural lemmas for Frob Translate Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/FrobTranslateLe.lean

import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
namespace TDAux
section Frob
variable {n : ℕ}
end Frob
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
end TDAux
namespace TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def Qp (ε : Fin (2 * r + k + 1) → Bool) (σ : Mat k r → (H →L[ℂ] H)) (x₀ : Mat k r) (w : H) (a : ℝ) (m : H) : Prop :=
  Formalism.REAL.SmoothOnG ε (coefX σ x₀ w m) ∧
    ∃ C : ℝ, ∀ g, Formalism.REAL.inUJ ε g → ‖coefX σ x₀ w m g‖ ≤ C * frob g ^ (-a)
end TDAux
namespace TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def Fw {M : Type*} [AddCommGroup M] [Module ℂ M] (E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ M) :
    List (Fin (2 * r + k + 1) × Fin (2 * r + k + 1)) → (Fin (2 * r + k + 1) → M) → (Fin (2 * r + k + 1) → M)
  | [] => id
  | p :: wd => fun f => LemK.tensVd E p.1 p.2 (Fw E wd f)
end TDAux
end ReciprocityTheory.ChartRestriction.DS.Lap


