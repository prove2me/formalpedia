-- Prove2me | Definitions.hex_cb.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_StalkContPf
-- name    : Development_EtaleCohomology_EtaleSheaves_StalkContPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:41.445807+00:00
-- url     : https://prove2.me/theorems/cb7bce3a-b884-499a-ae1c-de3d9ffae2e4
-- title:
--   Stalk Cont Pf
-- statement:
--   Definitions and structural lemmas for Stalk Cont Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkContPf.lean

import Definitions.hex_df.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_StalkGermPf
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.StalkGermPf GlobalTheory.StalkLimit
namespace LateralTheory.E.StalkContPf
set_option backward.isDefEq.respectTransparency false
variable {X S : Scheme.{0}}
end LateralTheory.E.StalkContPf


