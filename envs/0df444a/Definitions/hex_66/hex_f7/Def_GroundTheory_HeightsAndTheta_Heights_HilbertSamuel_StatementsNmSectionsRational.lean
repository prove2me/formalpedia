-- Prove2me | Definitions.hex_66.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRational
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRational
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:53:38.084022+00:00
-- url     : https://prove2.me/theorems/66f77c4c-2eb8-5743-b713-444c1754dca4
-- title:
--   Statements Nm Sections Rational
-- statement:
--   Definitions and structural lemmas for Statements Nm Sections Rational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsNmSectionsRational.lean

import Mathlib
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
def NmSectionsRational.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (a : K → ℕ),
    (∀ k, 1 ≤ a k) → (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → Birational y → KH.NormalGenericFibre y →
    ∃ τ₀ : ℕ, ∀ τ : ℕ, τ₀ ≤ τ → ∀ s ∈ chartLatNm y (fun k => (a k : ℤ)) τ,
      ∃ m : ℕ, 1 ≤ m ∧ (m : Ω) * s ∈ secM y (fun k => τ * a k)
end GroundTheory.Heights₂.Heights.HilbertSamuel


