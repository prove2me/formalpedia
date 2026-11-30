-- Prove2me | Definitions.hex_ee.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraSide
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraSide
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:34:39.974237+00:00
-- url     : https://prove2.me/theorems/eea647e8-306f-5645-b698-029a82690737
-- title:
--   Imports Extra Side
-- statement:
--   Definitions and structural lemmas for Imports Extra Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsExtraSide.lean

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
def MultiSerre.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (V : Ideal (MvPolynomial (Σ k, ι k) F)),
    NumbersDVR.IsMultiHomogIdeal V →
      ∀ᶠ m : K → ℤ in Filter.atTop,
        (∀ i : ℕ, 1 ≤ i → Subsingleton (cechHc ι (quotPart F V) m i)) ∧
        (Module.finrank F (cechHc ι (quotPart F V) m 0) : ℤ) = NumbersDVR.hilbFn V m
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


