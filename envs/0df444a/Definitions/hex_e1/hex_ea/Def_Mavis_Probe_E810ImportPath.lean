-- Prove2me | Definitions.hex_e1.hex_ea.Def_Mavis_Probe_E810ImportPath
-- name    : Mavis_Probe_E810ImportPath
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T02:42:19.198736+00:00
-- url     : https://prove2.me/theorems/e1ea66dc-f017-5ab1-b818-0d634f087fa7
-- title:
--   Probe: the published YuQ9 E810 card as an import provider for its three emitted namespaces
-- statement:
--   Instrumentation card. It imports only the published YuQ9_E810 definition card and opens the three namespaces that card emits (YuQ9.Reduction.Descartes, YuQ9.Reduction.SortHull, YuQ9). If the emitted namespace paths or the import path are wrong, the open directives fail to resolve.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_de.hex_02.Def_YuQ9_E810

namespace Mavis.Probe.E810Path

open YuQ9.Reduction.Descartes
open YuQ9.Reduction.SortHull
open YuQ9

example : True := trivial

end Mavis.Probe.E810Path


