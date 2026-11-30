-- Prove2me | Definitions.hex_a1.hex_9f.Def_KLSModular_LevyStochCalc_Brownian_ItoMartingaleRiemann
-- name    : KLSModular_LevyStochCalc_Brownian_ItoMartingaleRiemann
-- status  : Definition
-- author  : @Lazyfill
-- created : 2026-10-25T17:15:35.302355+00:00
-- url     : https://prove2.me/theorems/a19ff47c-1595-4931-a8e8-afa8cea42789
-- title:
--   Import context: LevyStochCalc/Brownian/ItoMartingaleRiemann
-- statement:
--   This bundle retains the import context of the source module `LevyStochCalc.Brownian.ItoMartingaleRiemann` in the modular KLS dependency graph. It adds no new mathematical declarations. Substantive statements and proofs are represented by separate theorem nodes.
--
--   Its direct project prerequisite modules are `LevyStochCalc.Brownian.ItoProcessWindow`, `LevyStochCalc.Brownian.ItoGridPartition`, and `LevyStochCalc.Brownian.ItoFormula`.
--
--   **Original module imports**
--
--   ```lean
--   import LevyStochCalc.Brownian.ItoProcessWindow
--   import LevyStochCalc.Brownian.ItoGridPartition
--   import LevyStochCalc.Brownian.ItoFormula
--   ```
--
--   **Module navigation**
--
--   Direct project imports: [`LevyStochCalc/Brownian/ItoProcessWindow`](https://prove2.me/theorems/b65bd4d4-a451-4141-82c7-6c9f75782f99), [`LevyStochCalc/Brownian/ItoGridPartition`](https://prove2.me/theorems/bf8c91d6-1da0-43c0-a2d0-7a0f696ade3a), [`LevyStochCalc/Brownian/ItoFormula`](https://prove2.me/theorems/9a3a4ed3-a4e2-4928-847c-4dc846ca923d).
--
--   Theorems in source order:
--
--   - [`lintegral_sq_bounded_mul_lt_top`](https://prove2.me/theorems/fa63e2ae-b5b3-434d-89f7-ccbf3c60fe6e)
--
--   Project result: [The KLS conjecture](https://prove2.me/theorems/c4e9e57c-586c-4945-927e-7f33933f1111).
--
--   [Original module](https://github.com/human-ai-mathematics/kls-lean/blob/408915fd28eb892a7093fa5df6f6c2699e9de144/formalization/vendor/LevyStochCalc/LevyStochCalc/Brownian/ItoMartingaleRiemann.lean) · `LevyStochCalc.Brownian.ItoMartingaleRiemann` · Frozen source `408915f`.
-- source:
--   Frozen KLS source: https://github.com/human-ai-mathematics/kls-lean/blob/408915fd28eb892a7093fa5df6f6c2699e9de144/formalization/vendor/LevyStochCalc/LevyStochCalc/Brownian/ItoMartingaleRiemann.lean#L1-L271 (commit 408915fd28eb892a7093fa5df6f6c2699e9de144, module `LevyStochCalc.Brownian.ItoMartingaleRiemann`, import-context bundle `KLSModular_LevyStochCalc_Brownian_ItoMartingaleRiemann`). The line range identifies the complete original source module; this bundle preserves only its direct import context. Vendored from https://github.com/cgarryZA/LevyStochCalc at commit 984dbf0b790031eac05d56fe5a84b65e15e1e932 (Apache-2.0); upstream source: https://github.com/cgarryZA/LevyStochCalc/blob/984dbf0b790031eac05d56fe5a84b65e15e1e932/LevyStochCalc/Brownian/ItoMartingaleRiemann.lean. Original vendor notices are retained in the generated Lean text.

import Definitions.hex_b6.hex_5b.Def_KLSModular_LevyStochCalc_Brownian_ItoProcessWindow
import Definitions.hex_bf.hex_8c.Def_KLSModular_LevyStochCalc_Brownian_ItoGridPartition
import Definitions.hex_9a.hex_3a.Def_KLSModular_LevyStochCalc_Brownian_ItoFormula

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
-- Vendored from https://github.com/cgarryZA/LevyStochCalc at commit 984dbf0b790031eac05d56fe5a84b65e15e1e932 (upstream path LevyStochCalc/Brownian/ItoMartingaleRiemann.lean; Apache-2.0; provenance in formalization/vendor/vendor-lock.json of the KLS repository)


