-- Prove2me | Definitions.hex_02.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegralInt
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegralInt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:35:54.215522+00:00
-- url     : https://prove2.me/theorems/0233fcdb-3159-4768-b6ee-d6e7a36a8725
-- title:
--   Statements Pull Section Integral Int
-- statement:
--   Definitions and structural lemmas for Statements Pull Section Integral Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPullSectionIntegralInt.lean

import Mathlib
import Definitions.hex_f3.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeDegreeInt
import Definitions.hex_ad.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormIntegral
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
def PullSectionIntegralInt.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (e : K → ℕ) (L : Fin (D + 1) → MRing ι) (q N M : ℕ),
    (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → (∀ k, 1 ≤ e k) → (∀ j, IsMultiHomog (L j) e) → (M : Ω) ≠ 0 →
    (∀ (d : K → ℕ) (g : MRing ι), IsMultiHomog g d → (∀ k, e k + N * Fintype.card (ι k) ≤ d k) →
      ∃ a : Fin (D + 1) → MRing ι, (∀ j, IsMultiHomog (a j) (d - e)) ∧
        (M : Ω) * aeval y g = ∑ j, aeval y (a j) * aeval y (L j)) →
    ∀ τ : ℕ, ∀ s ∈ chartLatNm y (fun k => ((q * e k : ℕ) : ℤ)) τ, ∀ j : Fin (D + 1), aeval y (L j) ≠ 0 →
      s / aeval y (L j) ^ (q * τ) ∈
        integralClosure
          (Algebra.adjoin ℤ (insert ((M : Ω)⁻¹) (Set.range fun i => aeval y (L i) / aeval y (L j)))) Ω
section Inhabitants
namespace PullSectionIntegralInt
def pointY : (Σ _ : Unit, Fin 1) → ℚ := fun _ => 1
end PullSectionIntegralInt
end Inhabitants
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


