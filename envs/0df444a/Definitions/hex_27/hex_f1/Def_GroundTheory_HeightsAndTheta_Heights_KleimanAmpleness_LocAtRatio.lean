-- Prove2me | Definitions.hex_27.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_LocAtRatio
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_LocAtRatio
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:53:14.998231+00:00
-- url     : https://prove2.me/theorems/27f18ba3-fac7-5955-b6c5-b71612026197
-- title:
--   Loc At Ratio
-- statement:
--   Definitions and structural lemmas for Loc At Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/LocAtRatio.lean

import Mathlib
import Definitions.hex_69.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTail
import Definitions.hex_fb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MConeMapOverBaseRename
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
noncomputable section
section Loc
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K' : Type} [Field K'] [Algebra k K']
  {N : ℕ} {x : Fin (N + 1) → Ω} {x' : Fin (N + 1) → K'}
  (hsp : Kleiman.primeOf (S := k) x ≤ Kleiman.primeOf (S := k) x')
include hsp
end Loc
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


