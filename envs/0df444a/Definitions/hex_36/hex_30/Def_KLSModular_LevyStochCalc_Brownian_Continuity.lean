-- Prove2me | Definitions.hex_36.hex_30.Def_KLSModular_LevyStochCalc_Brownian_Continuity
-- name    : KLSModular_LevyStochCalc_Brownian_Continuity
-- status  : Definition
-- author  : @Lazyfill
-- created : 2026-10-25T15:39:05.121061+00:00
-- url     : https://prove2.me/theorems/3630c4e9-dc90-4ab1-ad15-8b9fab946340
-- title:
--   Import context: LevyStochCalc/Brownian/Continuity
-- statement:
--   This bundle retains the import context of the source module `LevyStochCalc.Brownian.Continuity` in the modular KLS dependency graph. It adds no new mathematical declarations. Substantive statements and proofs are represented by separate theorem nodes.
--
--   Its direct project prerequisite modules are `LevyStochCalc.Brownian.Construction`, `LevyStochCalc.Brownian.ContinuityDyadicChaining`, and `LevyStochCalc.Brownian.ContinuityKolmogorovBounds`. It also directly imports the external prerequisite modules `Mathlib.Probability.Process.Kolmogorov` and `Mathlib.Probability.Distributions.Gaussian.Fernique`.
--
--   **Original module imports**
--
--   ```lean
--   import LevyStochCalc.Brownian.Construction
--   import LevyStochCalc.Brownian.ContinuityDyadicChaining
--   import LevyStochCalc.Brownian.ContinuityKolmogorovBounds
--   import Mathlib.Probability.Process.Kolmogorov
--   import Mathlib.Probability.Distributions.Gaussian.Fernique
--   ```
--
--   **Module navigation**
--
--   Direct project imports: [`LevyStochCalc/Brownian/Construction`](https://prove2.me/theorems/742cb048-99b1-4e53-bf9d-ffd292ffaaa3), [`LevyStochCalc/Brownian/ContinuityDyadicChaining`](https://prove2.me/theorems/70739fec-fa14-48e1-8f11-3b0c245eb2b3), [`LevyStochCalc/Brownian/ContinuityKolmogorovBounds`](https://prove2.me/theorems/db501a14-f954-4e21-a7e6-2ee411f6aff8).
--
--   Theorems in source order:
--
--   - [`kolmogorovChentsov_modification`](https://prove2.me/theorems/06013df0-2103-4bef-87bc-0201096de3aa)
--
--   Project result: [The KLS conjecture](https://prove2.me/theorems/c4e9e57c-586c-4945-927e-7f33933f1111).
--
--   [Original module](https://github.com/human-ai-mathematics/kls-lean/blob/408915fd28eb892a7093fa5df6f6c2699e9de144/formalization/vendor/LevyStochCalc/LevyStochCalc/Brownian/Continuity.lean) · `LevyStochCalc.Brownian.Continuity` · Frozen source `408915f`.
-- source:
--   Frozen KLS source: https://github.com/human-ai-mathematics/kls-lean/blob/408915fd28eb892a7093fa5df6f6c2699e9de144/formalization/vendor/LevyStochCalc/LevyStochCalc/Brownian/Continuity.lean#L1-L444 (commit 408915fd28eb892a7093fa5df6f6c2699e9de144, module `LevyStochCalc.Brownian.Continuity`, import-context bundle `KLSModular_LevyStochCalc_Brownian_Continuity`). The line range identifies the complete original source module; this bundle preserves only its direct import context. Vendored from https://github.com/cgarryZA/LevyStochCalc at commit 984dbf0b790031eac05d56fe5a84b65e15e1e932 (Apache-2.0); upstream source: https://github.com/cgarryZA/LevyStochCalc/blob/984dbf0b790031eac05d56fe5a84b65e15e1e932/LevyStochCalc/Brownian/Continuity.lean. Original vendor notices are retained in the generated Lean text.

import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_70.hex_73.Def_KLSModular_LevyStochCalc_Brownian_ContinuityDyadicChaining
import Definitions.hex_db.hex_50.Def_KLSModular_LevyStochCalc_Brownian_ContinuityKolmogorovBounds
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
-- Vendored from https://github.com/cgarryZA/LevyStochCalc at commit 984dbf0b790031eac05d56fe5a84b65e15e1e932 (upstream path LevyStochCalc/Brownian/Continuity.lean; Apache-2.0; provenance in formalization/vendor/vendor-lock.json of the KLS repository)


