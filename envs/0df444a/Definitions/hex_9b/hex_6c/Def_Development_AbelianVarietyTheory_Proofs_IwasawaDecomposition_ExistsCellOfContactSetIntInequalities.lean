-- Prove2me | Definitions.hex_9b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCellOfContactSetIntInequalities
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCellOfContactSetIntInequalities
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:19:13.578642+00:00
-- url     : https://prove2.me/theorems/9b6c35e0-3572-59ae-93ab-648a13d8c921
-- title:
--   Exists Cell Of Contact Set Int Inequalities
-- statement:
--   Definitions and structural lemmas for Exists Cell Of Contact Set Int Inequalities, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCellOfContactSetIntInequalities.lean

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_e1.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinkowskiWeylOrthantConeIntegralConstraintsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
namespace GlobalTheory.PolCell
section Contact
variable {X : Type} [AddCommGroup X] {m : ℕ}
variable {O : Type} [CommRing O] [Module O X]
end Contact
end GlobalTheory.PolCell


