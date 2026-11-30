-- Prove2me | Definitions.hex_62.hex_ca.Def_Development_EtaleCohomology_EtaleTrace_GenAwayEvalPf
-- name    : Development_EtaleCohomology_EtaleTrace_GenAwayEvalPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:31:11.732136+00:00
-- url     : https://prove2.me/theorems/62cae2f2-4931-5e15-b392-24efd22734e0
-- title:
--   Gen Away Eval Pf
-- statement:
--   Definitions and structural lemmas for Gen Away Eval Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenAwayEvalPf.lean

import Definitions.hex_05.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_GenInPf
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
namespace LateralTheory.EtaleTrace.Cov.GenInPf
variable {k : Type} [Field k] {N : ℕ}
end LateralTheory.EtaleTrace.Cov.GenInPf


