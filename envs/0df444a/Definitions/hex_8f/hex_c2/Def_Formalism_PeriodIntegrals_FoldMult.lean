-- Prove2me | Definitions.hex_8f.hex_c2.Def_Formalism_PeriodIntegrals_FoldMult
-- name    : Formalism_PeriodIntegrals_FoldMult
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T20:31:55.673943+00:00
-- url     : https://prove2.me/theorems/8fc28560-6592-46c0-8d71-6d0fd9bc9291
-- title:
--   Fold Mult
-- statement:
--   Definitions and structural lemmas for Fold Mult, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/FoldMult.lean

import Mathlib
import Definitions.hex_88.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_FoldBound
import Definitions.hex_2f.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareSeriesSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
namespace PI.FoldMult
def FoldMult : Prop :=
  ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G), DiscreteTopology Γ →
  ∀ (Ω : Set G), IsCompact Ω → (1 : G) ∈ Ω →
    (∀ x : G, 1 ≤ Formalism.L2.SG.FoldBound.mult Γ Ω x) ∧
    (∀ x : G, Formalism.L2.SG.FoldBound.mult Γ Ω x < ⊤) ∧
    (∀ γ ∈ Γ, ∀ x : G, Formalism.L2.SG.FoldBound.mult Γ Ω (γ * x) = Formalism.L2.SG.FoldBound.mult Γ Ω x) ∧
    Measurable (Formalism.L2.SG.FoldBound.mult Γ Ω)
end PI.FoldMult


