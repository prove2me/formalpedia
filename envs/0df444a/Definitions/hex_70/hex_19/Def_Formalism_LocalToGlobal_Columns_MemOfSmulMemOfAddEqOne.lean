-- Prove2me | Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
-- name    : Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T08:09:33.948351+00:00
-- url     : https://prove2.me/theorems/7019901a-edff-56c5-bb4a-68d7eb731fd3
-- title:
--   Mem Of Smul Mem Of Add Eq One
-- statement:
--   Definitions and structural lemmas for Mem Of Smul Mem Of Add Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MemOfSmulMemOfAddEqOne.lean

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
section Gen
end Gen
section Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Lat
section Transfer
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Transfer
section Deco
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Deco
end Formalism.L2.Col


