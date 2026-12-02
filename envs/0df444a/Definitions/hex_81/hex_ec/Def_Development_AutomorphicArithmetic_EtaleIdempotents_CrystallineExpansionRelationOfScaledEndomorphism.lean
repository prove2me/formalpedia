-- Prove2me | Definitions.hex_81.hex_ec.Def_Development_AutomorphicArithmetic_EtaleIdempotents_CrystallineExpansionRelationOfScaledEndomorphism
-- name    : Development_AutomorphicArithmetic_EtaleIdempotents_CrystallineExpansionRelationOfScaledEndomorphism
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:40:49.598162+00:00
-- url     : https://prove2.me/theorems/81ec6ab3-cad2-5c1a-b25f-637a63712657
-- title:
--   Crystalline Expansion Relation Of Scaled Endomorphism
-- statement:
--   Definitions and structural lemmas for Crystalline Expansion Relation Of Scaled Endomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/CrystallineExpansionRelationOfScaledEndomorphism.lean

import Definitions.hex_25.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VecZero
import Definitions.hex_7c.hex_e4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitOnOfDisj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison TensorProduct UpperTheory.Gal.crystallineComparison UpperTheory.Ru.crystallineComparison
section
variable {l : ℕ} [Fact l.Prime]
end


