-- Prove2me | Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CompPf
-- name    : Development_EtaleCohomology_EtaleSheaves_CompPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:33.728237+00:00
-- url     : https://prove2.me/theorems/982a7d7f-9dec-5bfb-acdc-23638246d601
-- title:
--   Comp Pf
-- statement:
--   Definitions and structural lemmas for Comp Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CompPf.lean

import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Polynomial
namespace LateralTheory.E.CompPf
open LateralTheory.E.t_E3Cut
section
variable {R D : Type} [CommRing R] [CommRing D] (h : R →+* D)
end
end LateralTheory.E.CompPf


