-- Prove2me | Definitions.hex_08.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModule
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModule
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:24:30.687241+00:00
-- url     : https://prove2.me/theorems/0827991c-a881-58df-9f5d-bc50792e5864
-- title:
--   Two Block Module
-- statement:
--   Definitions and structural lemmas for Two Block Module, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockModule.lean

import Mathlib
import Definitions.hex_38.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockCycle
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
noncomputable section
set_option linter.unusedSectionVars false
section Module
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def modPieceCard (J₁ J₂ : Ideal (MRing ι)) (a : K → ℕ) : ℕ :=
  (J₂.restrictScalars ℤ ⊓ mHom ι a).toAddSubgroup.relIndex (J₁.restrictScalars ℤ ⊓ mHom ι a).toAddSubgroup
def topComps (J : Ideal (MRing ι)) (d : ℕ) : Set (Ideal (MRing ι)) :=
  {W | W ∈ J.minimalPrimes ∧ IsRelevant W ∧
    ringKrullDim (MRing ι ⧸ W) = ((d + Fintype.card K : ℕ) : WithBot ℕ∞)}
end Module
section TwoBlock
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
def twoBlockMOuter (x x' : Ix κ → Ω) (c : κ) : Ideal (MRing (FinTwoTypeFamily κ)) :=
  twoBlockIdeal x x' ⊔ Ideal.span (Set.range fun j : κ => twoBlockDen c * X ⟨1, j⟩)
def twoBlockMInner (x x' : Ix κ → Ω) (l : Ix κ → ℤ) : Ideal (MRing (FinTwoTypeFamily κ)) :=
  twoBlockIdeal x x' ⊔ Ideal.span (Set.range fun i : κ => twoBlockNum l * X ⟨0, i⟩)
end TwoBlock
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


