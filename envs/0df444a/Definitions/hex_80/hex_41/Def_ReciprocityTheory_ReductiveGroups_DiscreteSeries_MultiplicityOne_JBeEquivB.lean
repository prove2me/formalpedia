-- Prove2me | Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:13:46.134491+00:00
-- url     : https://prove2.me/theorems/8041efcd-3452-4d84-9c32-8e1852dc5c9a
-- title:
--   JBe Equiv B
-- statement:
--   Definitions and structural lemmas for JBe Equiv B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeEquivB.lean

import Definitions.hex_c0.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivA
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
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
def shG (m : Mat k r) (x y : Mt k r) : Mt k r := (Matrix.of y * (Matrix.of x * m * (Matrix.of x)⁻¹) : Mat k r)
def shL (h0 m : Mat k r) : Mt k r × Mt k r → Mt k r × Mt k r := fun p => (rmulF h0 p.1, shG m p.1 p.2)
def shR (h0 m : Mat k r) (p : Mt k r × Mt k r) : Mt k r × Mt k r :=
  ((h0⁻¹ * Matrix.of p.1 : Mat k r), (h0⁻¹ * (m⁻¹ * Matrix.of p.2) * h0⁻¹⁻¹ : Mat k r))
end ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
end ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv


