-- Prove2me | Definitions.hex_ab.hex_16.Def_KLSModular_FunctionalInequalities_Probability_MomentMeasure_Normalization
-- name    : KLSModular_FunctionalInequalities_Probability_MomentMeasure_Normalization
-- status  : Definition
-- author  : @Lazyfill
-- created : 2026-10-25T16:59:38.606843+00:00
-- url     : https://prove2.me/theorems/ab168678-c2b4-4a84-b64b-71e05b4b5b05
-- title:
--   Import context: Probability/MomentMeasure/Normalization
-- statement:
--   This bundle retains the import context of the source module `FunctionalInequalities.Probability.MomentMeasure.Normalization` in the modular KLS dependency graph. It adds no new mathematical declarations. Substantive statements and proofs are represented by separate theorem nodes.
--
--   Its direct project prerequisite modules are `FunctionalInequalities.Analysis.Convex.Affine`, `FunctionalInequalities.Probability.ConvexSupport`, `FunctionalInequalities.Probability.MomentMeasure.Affine`, `FunctionalInequalities.Probability.MomentMeasure.Truncation`, and `FunctionalInequalities.Probability.MomentMeasure.Coercivity`.
--
--   **Original module imports**
--
--   ```lean
--   import FunctionalInequalities.Analysis.Convex.Affine
--   import FunctionalInequalities.Probability.ConvexSupport
--   import FunctionalInequalities.Probability.MomentMeasure.Affine
--   import FunctionalInequalities.Probability.MomentMeasure.Truncation
--   import FunctionalInequalities.Probability.MomentMeasure.Coercivity
--   ```
--
--   **Module navigation**
--
--   Direct project imports: [`Analysis/Convex/Affine`](https://prove2.me/theorems/ba0d4420-d959-4afc-bf5b-05caa7b55a1c), [`Probability/ConvexSupport`](https://prove2.me/theorems/883cc35c-d1e7-4fcf-9935-3f624629687e), [`Probability/MomentMeasure/Affine`](https://prove2.me/theorems/763df6ce-b81b-47cb-8b6b-d4d0c79b4571), [`Probability/MomentMeasure/Truncation`](https://prove2.me/theorems/38a6a66a-8ebb-44b4-a9b5-ac4aaa092cb2), [`Probability/MomentMeasure/Coercivity`](https://prove2.me/theorems/a4ce5d12-c4a7-484f-afc3-169e6c7d1a5c).
--
--   Theorems in source order:
--
--   - [`origin_mem_interior_domain_of_lower_bound`](https://prove2.me/theorems/c5c8b2a4-1168-4a59-aee9-15abcae98b6f)
--
--   Project result: [The KLS conjecture](https://prove2.me/theorems/c4e9e57c-586c-4945-927e-7f33933f1111).
--
--   [Original module](https://github.com/human-ai-mathematics/kls-lean/blob/408915fd28eb892a7093fa5df6f6c2699e9de144/formalization/FunctionalInequalities/Probability/MomentMeasure/Normalization.lean) · `FunctionalInequalities.Probability.MomentMeasure.Normalization` · Frozen source `408915f`.
-- source:
--   Frozen KLS source: https://github.com/human-ai-mathematics/kls-lean/blob/408915fd28eb892a7093fa5df6f6c2699e9de144/formalization/FunctionalInequalities/Probability/MomentMeasure/Normalization.lean#L1-L61 (commit 408915fd28eb892a7093fa5df6f6c2699e9de144, module `FunctionalInequalities.Probability.MomentMeasure.Normalization`, import-context bundle `KLSModular_FunctionalInequalities_Probability_MomentMeasure_Normalization`). The line range identifies the complete original source module; this bundle preserves only its direct import context.

import Definitions.hex_ba.hex_0d.Def_KLSModular_FunctionalInequalities_Analysis_Convex_Affine
import Definitions.hex_88.hex_3c.Def_KLSModular_FunctionalInequalities_Probability_ConvexSupport
import Definitions.hex_76.hex_3d.Def_KLSModular_FunctionalInequalities_Probability_MomentMeasure_Affine
import Definitions.hex_38.hex_a6.Def_KLSModular_FunctionalInequalities_Probability_MomentMeasure_Truncation
import Definitions.hex_a4.hex_ce.Def_KLSModular_FunctionalInequalities_Probability_MomentMeasure_Coercivity


