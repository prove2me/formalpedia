-- Prove2me | Definitions.hex_2d.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_ThmBChar0
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_ThmBChar0
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:34:34.375188+00:00
-- url     : https://prove2.me/theorems/2dad7c0e-bcc7-5635-bbc2-50971c97f274
-- title:
--   Thm BChar0
-- statement:
--   Definitions and structural lemmas for Thm BChar0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/BernsteinExponentBounds/ThmBChar0.lean

import Definitions.hex_c4.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_FrobeniusReciprocity_LocStep
import Definitions.hex_65.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_ThmA
import Definitions.hex_98.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerivPos
import Definitions.hex_d5.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_BernOf
import Definitions.hex_b4.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_HighestDerivativeProducts_HighestDerivProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.RgUd
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
end PositivityTheory.RgUd


