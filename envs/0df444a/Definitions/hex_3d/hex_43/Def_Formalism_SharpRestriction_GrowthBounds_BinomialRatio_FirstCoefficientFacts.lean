-- Prove2me | Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T09:35:32.48325+00:00
-- url     : https://prove2.me/theorems/3d430203-f921-4b89-9c31-05b4af0faceb
-- title:
--   First Coefficient Facts
-- statement:
--   Definitions and structural lemmas for First Coefficient Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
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
open Formalism.MainNotions.G
section Core
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}
def brk (C0 CE1 CE2 : ℝ) (X : Loc) (m : ℝ) : ℝ :=
  Real.exp (-(X.La C0) / 8) + X.k * X.Q * (m + X.N1 * X.k) / X.b' + 1 / X.Y + X.k * X.E0 C0 CE1 CE2 / X.a
end Core
end Formalism.MainNotions.ColumnSystems.Pf


