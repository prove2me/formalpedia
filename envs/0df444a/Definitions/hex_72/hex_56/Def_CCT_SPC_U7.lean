-- Prove2me | Definitions.hex_72.hex_56.Def_CCT_SPC_U7
-- name    : CCT_SPC_U7
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:54:21.017892+00:00
-- url     : https://prove2.me/theorems/7256e29f-5c68-5fdd-ad96-d38601cad94a
-- title:
--   Schedule-and-packing word program, support unit 7
-- statement:
--   Support unit 7 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPQF`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_02.hex_78.Def_CCT_SPC_U6

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI.SPQ

open ChenCapacityTerminals.Exact

theorem spq_probe_final' : ProbeSpec probeProg := spq_probe_final

end ChenCapacityTerminals.Exact.SPI.SPQ


end


