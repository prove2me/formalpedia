-- Prove2me | Definitions.hex_11.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestExtra
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestExtra
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:33:11.954868+00:00
-- url     : https://prove2.me/theorems/116e8ec6-36e4-5ce8-8df9-da17077c3222
-- title:
--   Imports Rest Extra
-- statement:
--   Definitions and structural lemmas for Imports Rest Extra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsRestExtra.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc quotPart mIdealOver)
def RayVanish.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ → ∀ β : K → ℤ, ∀ᶠ c : ℕ in Filter.atTop, ∀ i : ℕ, 1 ≤ i →
      Subsingleton (cechHc ι (quotPart F (mIdealOver F y)) (β + (c : ℤ) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) i)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


