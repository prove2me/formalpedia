-- Prove2me | Definitions.hex_10.hex_01.Def_Development_EtaleCohomology_EtaleTrace_ChartOverKPf
-- name    : Development_EtaleCohomology_EtaleTrace_ChartOverKPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:53:51.52597+00:00
-- url     : https://prove2.me/theorems/1001b3bb-0509-55bd-b711-8ef637327ace
-- title:
--   Chart Over KPf
-- statement:
--   Definitions and structural lemmas for Chart Over KPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/ChartOverKPf.lean

import Definitions.hex_77.hex_cb.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfGen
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
end LateralTheory.EtaleTrace.Cov


