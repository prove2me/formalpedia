-- Prove2me | Definitions.hex_3f.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_TranslateIntegrable
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_TranslateIntegrable
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:54:26.209195+00:00
-- url     : https://prove2.me/theorems/3f11ab5e-14e6-57e0-99c1-0977b28f785b
-- title:
--   Translate Integrable
-- statement:
--   Definitions and structural lemmas for Translate Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/TranslateIntegrable.lean

import Definitions.hex_7d.hex_61.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_ZeroOfOrbit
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
def ph (X : SigData k r) (d : ℝ) (y : Mat k r) : ℂ := (d : ℂ) * star (mc X X.w X.w y)
def tst (X : SigData k r) (B : X.Hs →ₗ[ℂ] Wp) (η : Mat k r → Wp) (v : X.Hs) (g : Mt k r) : ℂ :=
  (wr g : ℂ) * ⟪η (Matrix.of g), B (X.σ (Matrix.of g) v)⟫_ℂ
end ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit


