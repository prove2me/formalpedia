-- Prove2me | Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB
-- name    : KneserBipartiteSNFCore_9BJAGB
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T15:53:06.729175+00:00
-- url     : https://prove2.me/theorems/c773fe68-b041-59f2-a6c8-e05eecc51f16
-- title:
--   Core Lean 4 Definitions for Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 P
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse** (`ARR-2026-6NDWC2EK3A9BJAGB`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/KneserBipartiteSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-6NDWC2EK3A9BJAGB`](https://airr.science/papers/ARR-2026-6NDWC2EK3A9BJAGB/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Kneser and Bipartite Kneser Graphs: K_n Cycle-Space Distance Annihilation and Exact n=8 Perron Collapse", AIRR.SCIENCE record ARR-2026-6NDWC2EK3A9BJAGB, https://airr.science/papers/ARR-2026-6NDWC2EK3A9BJAGB/ â€” src/lean/KneserBipartiteSNFCore.lean (definitions)

-- Mathlib-free Lean 4.36.0 core arithmetic & spectral-balance identities for F146:
-- Kneser Graphs KG(n,k) and Bipartite Kneser Graphs H(n,k) SNFs.

namespace KneserBipartiteSNFCore

def edgeCount (n : Nat) : Nat := n * (n - 1) / 2
def k2Nullity (n : Nat) : Nat := edgeCount n - n
def k2Rank (n : Nat) : Nat := edgeCount n + n

end KneserBipartiteSNFCore


