-- Prove2me | Definitions.hex_4f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmodulePatchAtPrimeIsLatticeLocP
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmodulePatchAtPrimeIsLatticeLocP
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:47:30.615984+00:00
-- url     : https://prove2.me/theorems/4f2bb9fa-7568-5735-a00e-20ef967f3776
-- title:
--   Submodule Patch At Prime Is Lattice Loc P
-- statement:
--   Definitions and structural lemmas for Submodule Patch At Prime Is Lattice Loc P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubmodulePatchAtPrimeIsLatticeLocP.lean

import Mathlib
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_85.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PatchAtSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col GlobalTheory.InertExchange
open Classical
namespace GlobalTheory.InertExchange
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end GlobalTheory.InertExchange


