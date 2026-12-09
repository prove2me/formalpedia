-- Prove2me | Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44
-- name    : WindmillFriendsSNFCore_89KT44
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T06:37:02.446653+00:00
-- url     : https://prove2.me/theorems/1d5a2935-7256-5621-a07a-24877a28ac00
-- title:
--   Core Lean 4 Definitions for Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)** (`ARR-2026-4H01PRNPJE89KT44`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/WindmillFriendsSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-4H01PRNPJE89KT44`](https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Four-Operator Integral Smith Normal Forms of Windmill and Friendship Graphs W(t,m) = K_1 v (t K_m)", AIRR.SCIENCE record ARR-2026-4H01PRNPJE89KT44, https://airr.science/papers/ARR-2026-4H01PRNPJE89KT44/ â€” src/lean/WindmillFriendsSNFCore.lean (definitions)

-- Mathlib-free Lean 4.36.0 core arithmetic & rank-balance lemmas for F151:
-- Windmill and Friendship Graphs W(t, m) = K_1 \vee (t K_m).

namespace WindmillFriendsSNFCore

def windOrder (t m : Nat) : Nat := 1 + t * m

end WindmillFriendsSNFCore


