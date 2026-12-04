-- Prove2me | Definitions.hex_8d.hex_dc.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunChar
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_FunChar
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:35:54.142693+00:00
-- url     : https://prove2.me/theorems/8ddce70b-3203-5c1c-900c-2d66ade845d2
-- title:
--   Fun Char
-- statement:
--   Definitions and structural lemmas for Fun Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunChar.lean

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_0f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharactersAgreeInertUnramified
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
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
end PositivityTheory.Sph
end


