-- Prove2me | Definitions.hex_f8.hex_cf.Def_Formalism_SharpRestriction_SmoothDesignExistence_AdmissibleTopsMertens
-- name    : Formalism_SharpRestriction_SmoothDesignExistence_AdmissibleTopsMertens
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:28:30.65366+00:00
-- url     : https://prove2.me/theorems/f8cfa1ba-5d0c-52f7-844c-964eae8b5db4
-- title:
--   Admissible Tops Mertens
-- statement:
--   Definitions and structural lemmas for Admissible Tops Mertens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/AdmissibleTopsMertens.lean

import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Definitions.hex_be.hex_4b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSa
import Definitions.hex_91.hex_32.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSb
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Pk
open Formalism.BasicNotions
def TopsF {eps : ℝ} (Fm : FamP eps) : Prop := ChosenTT Fm ∧ ∃ Cb : ℝ, 0 < Cb ∧ ChosenBad Fm Cb
end Formalism.MainNotions.Pk
end


