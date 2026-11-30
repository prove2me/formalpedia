-- Prove2me | Definitions.hex_40.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_JetSpanPf
-- name    : Development_EtaleCohomology_EtaleTrace_JetSpanPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:26:14.627985+00:00
-- url     : https://prove2.me/theorems/40f4a0f6-b9ab-54b8-90ae-7ba4c98b6299
-- title:
--   Jet Span Pf
-- statement:
--   Definitions and structural lemmas for Jet Span Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/JetSpanPf.lean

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
namespace LateralTheory.EtaleTrace.JetSpanPf
variable {k K : Type} [Field k] [Field K] [Algebra k K]
def T {n : ℕ} (v : Fin n → K) : Submodule K Ω[K⁄k] :=
  (Submodule.span K (Set.range (LateralTheory.EtaleTrace.Cov.jet k v))).comap (LinearMap.inr K K Ω[K⁄k])
end LateralTheory.EtaleTrace.JetSpanPf


