-- Prove2me | Definitions.hex_06.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QuotientDistinguishedTorsionFree
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QuotientDistinguishedTorsionFree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:13:57.54175+00:00
-- url     : https://prove2.me/theorems/0663e57b-8b6c-5b57-b28b-1d18bb119dc6
-- title:
--   Quotient Distinguished Torsion Free
-- statement:
--   Definitions and structural lemmas for Quotient Distinguished Torsion Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/QuotientDistinguishedTorsionFree.lean

import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Definitions.hex_84.hex_12.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CoeffEqZeroOfSumEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
noncomputable def wdeg (g : O⟦X⟧) : ℕ := (g.map (IsLocalRing.residue O)).order.toNat
def IsDist (g : O⟦X⟧) : Prop := g.map (IsLocalRing.residue O) ≠ 0
end Formalism.MainNotions.N.FrobeniusPowerSeries


