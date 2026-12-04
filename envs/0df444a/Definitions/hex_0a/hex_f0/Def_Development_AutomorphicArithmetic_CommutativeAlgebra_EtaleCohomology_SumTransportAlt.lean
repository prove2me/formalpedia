-- Prove2me | Definitions.hex_0a.hex_f0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SumTransportAlt
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SumTransportAlt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:58:59.079244+00:00
-- url     : https://prove2.me/theorems/0af09465-725e-513e-97e5-d113361e73c3
-- title:
--   Sum Transport Alt
-- statement:
--   Definitions and structural lemmas for Sum Transport Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/SumTransportAlt.lean

import Definitions.hex_8a.hex_bb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PullbackDecomposition
import Definitions.hex_4e.hex_77.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrystallineAlgebraAlgebraMap
import Definitions.hex_4c.hex_fb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TheoryEx
import Definitions.hex_ad.hex_6d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SumSecEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits GroundTheory.PAdicHodge CrystallineSemistableComparison
namespace UpperTheory.Ru.crystallineComparison
variable {l : ℕ} [Fact l.Prime]
end UpperTheory.Ru.crystallineComparison


