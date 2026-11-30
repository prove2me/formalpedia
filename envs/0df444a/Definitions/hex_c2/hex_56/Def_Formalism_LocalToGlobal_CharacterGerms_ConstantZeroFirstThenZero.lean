-- Prove2me | Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
-- name    : Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:28:07.145106+00:00
-- url     : https://prove2.me/theorems/c256bb25-5145-4559-b665-c7be803c717d
-- title:
--   Constant Zero First Then Zero
-- statement:
--   Definitions and structural lemmas for Constant Zero First Then Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
variable (G : FGLaw C dd) {A : PS C 1 dd} {c : PS C 2 dd}
end ZeroPointGroupLaw
end Formalism.L2.FormalSeriesBounds


