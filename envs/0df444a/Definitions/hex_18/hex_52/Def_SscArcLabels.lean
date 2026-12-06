-- Prove2me | Definitions.hex_18.hex_52.Def_SscArcLabels
-- name    : SscArcLabels
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:42.525024+00:00
-- url     : https://prove2.me/theorems/18520ad7-59d0-5df0-b915-1609c02b657e
-- title:
--   Directed graphs from indexed edges
-- statement:
--   An indexed family of directed edges is mapped to its set of ordered vertex pairs, discarding any repeated pair.

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries
import Definitions.hex_28.hex_9f.Def_SscInputs

namespace Ssc.HamCuts

def graphOf {m n : ℕ} (src dst : Fin m → Fin n) (S : Finset (Fin m)) : Arcs n :=
  S.image (fun e => (src e,dst e))

end Ssc.HamCuts


