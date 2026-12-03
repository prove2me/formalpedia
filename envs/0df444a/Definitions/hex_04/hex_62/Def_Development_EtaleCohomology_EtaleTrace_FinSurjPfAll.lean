-- Prove2me | Definitions.hex_04.hex_62.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfAll
-- name    : Development_EtaleCohomology_EtaleTrace_FinSurjPfAll
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T23:44:32.002153+00:00
-- url     : https://prove2.me/theorems/0462abf2-fd84-5fe6-9a24-3b7c23d60d87
-- title:
--   Fin Surj Pf All
-- statement:
--   Definitions and structural lemmas for Fin Surj Pf All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FinSurjPfAll.lean

import Definitions.hex_93.hex_72.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
namespace LateralTheory.EtaleTrace.Cov
end Cov
end EtaleTrace
end LateralTheory
end


