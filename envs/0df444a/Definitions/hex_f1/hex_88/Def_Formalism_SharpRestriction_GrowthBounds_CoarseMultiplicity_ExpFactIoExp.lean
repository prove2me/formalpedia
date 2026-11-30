-- Prove2me | Definitions.hex_f1.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ExpFactIoExp
-- name    : Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ExpFactIoExp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:23:36.868345+00:00
-- url     : https://prove2.me/theorems/f1888a72-4758-533f-bc58-acd6e71ecca8
-- title:
--   Exp Fact Io Exp
-- statement:
--   Definitions and structural lemmas for Exp Fact Io Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/ExpFactIoExp.lean

import Definitions.hex_d0.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FactAbs
import Definitions.hex_b0.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockMonomial
import Definitions.hex_44.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Kummer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees MvPolynomial
def Rblk (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m) : ℕ :=
  open Classical in
  ∏ x ∈ Finset.univ \ (Finset.univ.image (symVar C0 CE1 CE2 X j)), (baseExp C0 CE1 CE2 X j b x).factorial
end Formalism.MainNotions.ColumnSystems.Pf


