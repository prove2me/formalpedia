-- Prove2me | Definitions.hex_93.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraAlt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraAlt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T00:35:40.828668+00:00
-- url     : https://prove2.me/theorems/9386064a-6442-5332-91f1-153e9419cc56
-- title:
--   Imports Extra Alt
-- statement:
--   Definitions and structural lemmas for Imports Extra Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsExtraAlt.lean

import Mathlib
import Definitions.hex_aa.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerTail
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
def ModelPoint.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ →
    ∀ (K' : Type) [Field K'] [Algebra F K'] (y' : (Σ k, ι k) → K'),
      (∀ k, ∃ i, y' ⟨k, i⟩ ≠ 0) → mIdealOver F y ≤ mIdealOver F y' →
      IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y' k₀
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


