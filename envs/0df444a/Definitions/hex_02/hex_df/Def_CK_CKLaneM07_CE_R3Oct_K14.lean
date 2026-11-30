-- Prove2me | Definitions.hex_02.hex_df.Def_CK_CKLaneM07_CE_R3Oct_K14
-- name    : CK_CKLaneM07_CE_R3Oct_K14
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-07T11:19:14.156983+00:00
-- url     : https://prove2.me/theorems/02dfa402-f7ca-46ed-ab66-1d6450de74a2
-- title:
--   Courtade–Kumar proof module `CKLaneM07.CE.R3Oct.K14` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneM07.CE.R3Oct.K14` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneM07.CE.R3Oct.K14` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneM07.CE.R3Oct.K14 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneM07/CE/R3Oct/K14.lean)

import Definitions.hex_64.hex_23.Def_CK_CKLaneM07_CE_R3Roots
import Definitions.hex_6a.hex_fd.Def_CK_CKLaneM07_CE_R3Glue
import Definitions.hex_ed.hex_70.Def_CK_CKLaneM07_CE_R3Cells_K14_S0000__4
import Definitions.hex_e7.hex_a6.Def_CK_CKLaneM07_CE_R3Cells_K14_S0004__3
import Definitions.hex_d8.hex_84.Def_CK_CKLaneM07_CE_R3Cells_K14_S0007
import Definitions.hex_7a.hex_96.Def_CK_CKLaneM07_CE_R3Cells_K14_S0008

-- ===== source module CKLaneM07.CE.R3Oct.K14 =====
section

/-! Lane M07 row-3 octave k=14: 9 shards glued along the generated skeleton (R3Glue). -/

namespace CKLaneM07.CE.R3Oct.K14

open CKLaneN1 CKLaneM07.CE.R3Roots CKLaneM07.CE.R3Glue

set_option maxRecDepth 100000 in
theorem sem : CKLaneN1.R3.Sem root14 :=
  sem_node 0
    (sem_node 1
      (sem_node 1
        (sem_eq (by decide +kernel) CKLaneM07.CE.R3Cells.K14.S0000.sem)
        (sem_node 2
          (sem_node 2
            (sem_eq (by decide +kernel) CKLaneM07.CE.R3Cells.K14.S0001.sem)
            (sem_eq (by decide +kernel) CKLaneM07.CE.R3Cells.K14.S0002.sem))
          (sem_eq (by decide +kernel) CKLaneM07.CE.R3Cells.K14.S0003.sem)))
      (sem_node 2
        (sem_node 2
          (sem_eq (by decide +kernel) CKLaneM07.CE.R3Cells.K14.S0004.sem)
          (sem_eq (by decide +kernel) CKLaneM07.CE.R3Cells.K14.S0005.sem))
        (sem_eq (by decide +kernel) CKLaneM07.CE.R3Cells.K14.S0006.sem)))
    (sem_node 1
      (sem_eq (by decide +kernel) CKLaneM07.CE.R3Cells.K14.S0007.sem)
      (sem_eq (by decide +kernel) CKLaneM07.CE.R3Cells.K14.S0008.sem))

end CKLaneM07.CE.R3Oct.K14

end


