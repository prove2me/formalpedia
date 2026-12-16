-- Prove2me | Definitions.hex_3e.hex_24.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDuality
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_HoweDuality
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T14:51:12.359487+00:00
-- url     : https://prove2.me/theorems/3e249a47-ad7c-5ddf-b907-9a8da6411a48
-- title:
--   Howe Duality
-- statement:
--   Definitions and structural lemmas for Howe Duality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/HoweDuality.lean

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_61.hex_0e.Def_Development_WeilBound_ThetaLifts_SphericalLattices_UnrAtDiv
import Definitions.hex_23.hex_80.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocDataV
import Definitions.hex_a1.hex_7c.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocDataVAlt
import Definitions.hex_a4.hex_14.Def_Development_WeilBound_ThetaLifts_SphericalLattices_GenOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Sph
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
end PositivityTheory.Sph
end


