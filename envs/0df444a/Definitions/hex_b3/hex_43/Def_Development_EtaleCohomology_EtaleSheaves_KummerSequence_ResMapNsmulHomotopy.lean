-- Prove2me | Definitions.hex_b3.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_ResMapNsmulHomotopy
-- name    : Development_EtaleCohomology_EtaleSheaves_KummerSequence_ResMapNsmulHomotopy
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T21:57:57.936133+00:00
-- url     : https://prove2.me/theorems/b343f9b9-3673-5ab4-bbf7-72a5d2efd153
-- title:
--   Res Map Nsmul Homotopy
-- statement:
--   Definitions and structural lemmas for Res Map Nsmul Homotopy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/ResMapNsmulHomotopy.lean

import Definitions.hex_0d.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumDeltaPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf
import Definitions.hex_da.hex_a7.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPfGlue
import Definitions.hex_2e.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPf
import Definitions.hex_66.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_GmSepPf
import Definitions.hex_83.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPowPf
import Definitions.hex_57.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPrimPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
namespace LateralTheory.E.H2CurveOrder
open LateralTheory.E.E4 LeafKumSeqPf KummerH0Surjection
end LateralTheory.E.H2CurveOrder
end


