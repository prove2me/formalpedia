-- Prove2me | Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
-- name    : Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:27:55.468575+00:00
-- url     : https://prove2.me/theorems/03808a8b-91b4-4182-a929-ac6057766b81
-- title:
--   Row Tie PGerm
-- statement:
--   Definitions and structural lemmas for Row Tie PGerm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
namespace PartialDerivEval
section Ev
variable {R : Type} [CommRing R] {d : ℕ}
def Z0 {m n : ℕ} (a : Fin m → Pt R n d) : Prop := ∀ k i, constantCoeff (a k i) = 0
theorem hasSubst_ev {m n : ℕ} {a : Fin m → Pt R n d} (ha : Z0 a) :
    HasSubst (fun p : Fin m × Fin d => a p.1 p.2) :=
  hasSubst_of_constantCoeff_zero fun p => ha p.1 p.2
variable {m n : ℕ} {a : Fin m → Pt R n d}
end Ev
section IntSec
variable {C : Type} [Field C] {V : VF C} {τ : Type}
end IntSec
section FBSec
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
end FBSec
end PartialDerivEval
open PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
end Formalism.L2.FormalSeriesBounds


