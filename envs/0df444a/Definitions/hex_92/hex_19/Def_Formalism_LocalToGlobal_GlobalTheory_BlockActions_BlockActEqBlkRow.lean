-- Prove2me | Definitions.hex_92.hex_19.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlockActEqBlkRow
-- name    : Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlockActEqBlkRow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T20:23:10.991393+00:00
-- url     : https://prove2.me/theorems/92199da6-4327-57cf-ad1c-f16808b47606
-- title:
--   Block Act Eq Blk Row
-- statement:
--   Definitions and structural lemmas for Block Act Eq Blk Row, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BlockActEqBlkRow.lean

import Definitions.hex_5d.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MapBrTenL
import Definitions.hex_25.hex_9e.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfClasses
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
section Indep
variable {ι : Type} [Fintype ι] {n : ℕ}
end Indep
section At
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
end At
end Formalism.L2.GlobalTheoryTheory.Br


