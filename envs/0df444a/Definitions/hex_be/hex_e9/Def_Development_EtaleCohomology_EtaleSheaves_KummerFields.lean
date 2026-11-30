-- Prove2me | Definitions.hex_be.hex_e9.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields
-- name    : Development_EtaleCohomology_EtaleSheaves_KummerFields
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T22:37:19.765643+00:00
-- url     : https://prove2.me/theorems/bee93275-0111-48cc-9dfd-932d5d8600f4
-- title:
--   Kummer Fields
-- statement:
--   Definitions and structural lemmas for Kummer Fields, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerFields.lean

import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
import Definitions.hex_b3.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_ResMapNsmulHomotopy
import Definitions.hex_e0.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuPf
import Definitions.hex_6a.hex_1f.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields_H0Naturality
import Definitions.hex_6b.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields_GmSecSurj
import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.LeafKumFieldPf
open LateralTheory.E.E4
end LateralTheory.E.LeafKumFieldPf


