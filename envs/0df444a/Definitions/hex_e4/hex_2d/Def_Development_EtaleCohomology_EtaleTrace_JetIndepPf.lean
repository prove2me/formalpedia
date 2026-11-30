-- Prove2me | Definitions.hex_e4.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_JetIndepPf
-- name    : Development_EtaleCohomology_EtaleTrace_JetIndepPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:26:21.18013+00:00
-- url     : https://prove2.me/theorems/e42da68a-ba74-5d00-acd8-25931e609a91
-- title:
--   Jet Indep Pf
-- statement:
--   Definitions and structural lemmas for Jet Indep Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetIndepPf.lean

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace LateralTheory.EtaleTrace.Cov
variable {k K : Type} [Field k] [Field K] [Algebra k K]
end LateralTheory.EtaleTrace.Cov


