-- Prove2me | Definitions.hex_3c.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsFinite
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsFinite
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:52:58.621285+00:00
-- url     : https://prove2.me/theorems/3c62c7af-c3b4-5648-9354-d162c72e3a44
-- title:
--   Statements Nm Sections Finite
-- statement:
--   Definitions and structural lemmas for Statements Nm Sections Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsNmSectionsFinite.lean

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
def NmSectionsFinite.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (a : K → ℕ),
    (∀ k, 1 ≤ a k) → (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → Birational y → ∀ τ₂ : ℕ,
    ∃ (J : Type) (_ : Fintype J) (d : J → ℕ) (e : J → Ω) (τ₁ : ℕ),
      (∀ j, τ₂ ≤ d j ∧ d j ≤ τ₁ ∧ e j ∈ chartLatNm y (fun k => (a k : ℤ)) (d j)) ∧
      ∀ τ : ℕ, τ₁ ≤ τ → ∀ s ∈ chartLatNm y (fun k => (a k : ℤ)) τ,
        ∃ r : J → Ω, (∀ j, r j ∈ secM y (fun k => (τ - d j) * a k)) ∧ s = ∑ j, r j * e j
end GroundTheory.Heights₂.Heights.HilbertSamuel


