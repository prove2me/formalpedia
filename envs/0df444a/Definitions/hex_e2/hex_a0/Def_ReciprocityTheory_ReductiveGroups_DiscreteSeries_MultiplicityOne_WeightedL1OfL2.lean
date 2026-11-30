-- Prove2me | Definitions.hex_e2.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_WeightedL1OfL2
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_WeightedL1OfL2
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T10:40:36.213636+00:00
-- url     : https://prove2.me/theorems/e2a0c679-9836-5ca5-92b2-8ef5d8f8622c
-- title:
--   Weighted L1 Of L2
-- statement:
--   Definitions and structural lemmas for Weighted L1 Of L2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/WeightedL1OfL2.lean

import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
def orbL (D : RealPlaceData k r Wp Wp) (f : Mt k r → ℝ≥0∞) (x : Mt k r) : ℝ≥0∞ :=
  ∫⁻ p, f (Gm p x) ∂(D.μW.prod D.μN)
def wt (x : Mt k r) : ℝ≥0∞ := bcPow (2 * AB k r) x
def WeightedL1Bound (D : RealPlaceData k r Wp Wp) (X : SigData k r) (E : Submodule ℂ X.Hs) (B : X.Hs →ₗ[ℂ] Wp) : Prop :=
  ∃ C : ℝ, ∀ v ∈ E,
    Integrable (fun y : Mt k r => gN (Matrix.of y) ^ (-(2 * AB k r)) * ‖B (X.σ (Matrix.of y) v)‖) D.μG ∧
      ∫ y : Mt k r, gN (Matrix.of y) ^ (-(2 * AB k r)) * ‖B (X.σ (Matrix.of y) v)‖ ∂D.μG ≤ C * ‖v‖
end ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit


