-- Prove2me | Definitions.hex_93.hex_0c.Def_Development_EtaleCohomology_EtaleTrace_GenOnAgreePf
-- name    : Development_EtaleCohomology_EtaleTrace_GenOnAgreePf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:37:38.263336+00:00
-- url     : https://prove2.me/theorems/930c4f47-59cb-5bce-a47a-57219bd38571
-- title:
--   Gen On Agree Pf
-- statement:
--   Definitions and structural lemmas for Gen On Agree Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOnAgreePf.lean

import Definitions.hex_9f.hex_bd.Def_Development_EtaleCohomology_EtaleTrace_GenOutGluePf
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
variable {k : Type} [Field k] {N : ℕ}
instance isIso_stalkMap_ι (X : Scheme.{0}) (U : X.Opens) (x : U) : IsIso (U.ι.stalkMap x) :=
  (IsOpenImmersion.iff_isIso_stalkMap.1 inferInstance).2 _
end LateralTheory.EtaleTrace.Cov


