-- Prove2me | Definitions.hex_f7.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_PushPf
-- name    : Development_EtaleCohomology_EtaleSheaves_PushPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T09:43:30.442247+00:00
-- url     : https://prove2.me/theorems/f7243873-dca1-5bf1-b716-1347110d5bfb
-- title:
--   Push Pf
-- statement:
--   Definitions and structural lemmas for Push Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushPf.lean

import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp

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
namespace LateralTheory.E.PushPf
open LateralTheory.E.t_E3Cut
section
variable {C D : Type} [CommRing C] [CommRing D] (v : C →+* D) (Q : Ideal D) [Q.IsPrime]
abbrev phi : C →+* D ⧸ Q := (Ideal.Quotient.mk Q).comp v
end
end LateralTheory.E.PushPf
namespace LateralTheory.E.PushPf
open LateralTheory.E.t_E3Cut TensorProduct
end LateralTheory.E.PushPf


