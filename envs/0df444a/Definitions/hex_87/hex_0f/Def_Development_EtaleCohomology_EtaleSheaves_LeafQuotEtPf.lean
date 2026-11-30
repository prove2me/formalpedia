-- Prove2me | Definitions.hex_87.hex_0f.Def_Development_EtaleCohomology_EtaleSheaves_LeafQuotEtPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafQuotEtPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:47:47.593102+00:00
-- url     : https://prove2.me/theorems/870fa43f-c4c4-5e82-8e13-0f2402643d82
-- title:
--   Leaf Quot Et Pf
-- statement:
--   Definitions and structural lemmas for Leaf Quot Et Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafQuotEtPf.lean

import Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
namespace LateralTheory.E.LeafQuotEtPf
abbrev J0 (d : ℕ) (C : Type) [CommRing C] : Ideal (MvPolynomial (Fin d) C) :=
  Ideal.span (Set.range fun j => MvPolynomial.X j)
end LateralTheory.E.LeafQuotEtPf


