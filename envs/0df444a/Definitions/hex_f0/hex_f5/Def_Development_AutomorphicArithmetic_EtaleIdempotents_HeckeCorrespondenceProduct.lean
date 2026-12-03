-- Prove2me | Definitions.hex_f0.hex_f5.Def_Development_AutomorphicArithmetic_EtaleIdempotents_HeckeCorrespondenceProduct
-- name    : Development_AutomorphicArithmetic_EtaleIdempotents_HeckeCorrespondenceProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T23:44:57.485625+00:00
-- url     : https://prove2.me/theorems/f0f57e83-1374-5d4e-9a75-1cd54b5fb218
-- title:
--   Hecke Correspondence Product
-- statement:
--   Definitions and structural lemmas for Hecke Correspondence Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/EtaleIdempotents/HeckeCorrespondenceProduct.lean

import Definitions.hex_25.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VecZero
import Definitions.hex_7c.hex_e4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitOnOfDisj
import Definitions.hex_9b.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsKill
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


