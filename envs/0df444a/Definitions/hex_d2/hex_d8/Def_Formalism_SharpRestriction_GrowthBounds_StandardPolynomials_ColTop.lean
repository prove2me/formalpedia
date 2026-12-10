-- Prove2me | Definitions.hex_d2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColTop
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColTop
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T08:22:22.873475+00:00
-- url     : https://prove2.me/theorems/d2d858dc-e27e-565f-8d45-97014c7ccf66
-- title:
--   Col Top
-- statement:
--   Definitions and structural lemmas for Col Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColTop.lean

import Definitions.hex_2c.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProd
import Definitions.hex_d3.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDChain
import Definitions.hex_4f.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXNum
import Definitions.hex_5f.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXPH
import Definitions.hex_91.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSum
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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.ColF Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
end Formalism.MainNotions.ColumnSystems.Pf


