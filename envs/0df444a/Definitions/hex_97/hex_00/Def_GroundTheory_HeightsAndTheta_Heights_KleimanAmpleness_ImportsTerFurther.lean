-- Prove2me | Definitions.hex_97.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerFurther
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerFurther
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T00:44:24.831735+00:00
-- url     : https://prove2.me/theorems/9700146f-03f8-5898-910b-20422f3a63da
-- title:
--   Imports Ter Further
-- statement:
--   Definitions and structural lemmas for Imports Ter Further, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsTerFurther.lean

import Mathlib
import Definitions.hex_93.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraAlt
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
def ChartKernel.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) (Ω : Type) [Field Ω]
    [Algebra S Ω] (y : (Σ k, ι k) → Ω) (Ω' : Type) [Field Ω'] [Algebra S Ω'] (y' : (Σ k, ι k) → Ω'),
    mIdealOver S y ≤ mIdealOver S y' → ∀ c : ∀ k, ι k, (∀ k, y' ⟨k, c k⟩ ≠ 0) →
      ∀ g : MvPolynomial (Σ k, ι k) S, aeval (fun p => y p / y ⟨p.1, c p.1⟩) g = 0 →
        aeval (fun p => y' p / y' ⟨p.1, c p.1⟩) g = 0
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


