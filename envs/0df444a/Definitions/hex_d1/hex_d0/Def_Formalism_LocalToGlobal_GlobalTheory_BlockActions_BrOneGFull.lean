-- Prove2me | Definitions.hex_d1.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrOneGFull
-- name    : Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrOneGFull
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T20:54:44.921386+00:00
-- url     : https://prove2.me/theorems/d1d0651e-f7ff-5403-9f1a-06dcbea438e8
-- title:
--   Br One GFull
-- statement:
--   Definitions and structural lemmas for Br One GFull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BrOneGFull.lean

import Definitions.hex_92.hex_19.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlockActEqBlkRow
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
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
end Formalism.L2.GlobalTheoryTheory.Br


