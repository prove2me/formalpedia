-- Prove2me | Definitions.hex_4e.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MapMemCSpanOfRat
-- name    : Formalism_LocalToGlobal_GlobalTheory_BlockActions_MapMemCSpanOfRat
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T22:53:57.176423+00:00
-- url     : https://prove2.me/theorems/4e669ac3-01db-5b03-868d-b31a6c7a03d5
-- title:
--   Map Mem CSpan Of Rat
-- statement:
--   Definitions and structural lemmas for Map Mem CSpan Of Rat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/MapMemCSpanOfRat.lean

import Definitions.hex_d1.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrOneGFull
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
end Formalism.L2.GlobalTheoryTheory.Br


