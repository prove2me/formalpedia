-- Prove2me | Definitions.hex_38.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockCycle
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockCycle
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:15:32.44381+00:00
-- url     : https://prove2.me/theorems/38daa5a2-dfe9-5f20-a20f-74ffcd52ef30
-- title:
--   Two Block Cycle
-- statement:
--   Definitions and structural lemmas for Two Block Cycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockCycle.lean

import Mathlib
import Definitions.hex_fd.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModel
import Definitions.hex_e3.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_IsRatSectionOn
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
section Cycle
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical in

def vertCycleNum (P : Ideal (MRing ι)) (s : MRing ι) {n : ℕ} (e : Fin n → K → ℤ) : ℝ :=
  ∑ᶠ W ∈ divSupp P s, (multAt (P ⊔ Ideal.span {s}) W : ℝ) *
    (if IsHorizontal W then 0 else (geoNum n W e : ℝ) * Real.log (charOf W))
end Cycle
section TwoBlock
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
def twoBlockDen (c : κ) : MRing (FinTwoTypeFamily κ) :=
  X ⟨0, c⟩
def twoBlockNum (l : Ix κ → ℤ) : MRing (FinTwoTypeFamily κ) :=
  ∑ j : Ix κ, MvPolynomial.C (l j) * X ⟨1, j.2⟩
def twoBlockVert (x x' : Ix κ → Ω) (c : κ) (l : Ix κ → ℤ) {n : ℕ} (e : Fin n → Fin 2 → ℤ) : ℝ :=
  vertCycleNum (twoBlockIdeal x x') (twoBlockNum l) e - vertCycleNum (twoBlockIdeal x x') (twoBlockDen c) e
def twoBlockDegList (D i : ℕ) : Fin D → Fin 2 → ℤ :=
  fun j => if (j : ℕ) < i then Pi.single 0 1 else Pi.single 1 1
end TwoBlock
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


