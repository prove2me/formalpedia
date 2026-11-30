-- Prove2me | Definitions.hex_df.hex_c6.Def_KLSModular_FunctionalInequalities_Probability_Product
-- name    : KLSModular_FunctionalInequalities_Probability_Product
-- status  : Definition
-- author  : @Lazyfill
-- created : 2026-10-25T16:17:15.888775+00:00
-- url     : https://prove2.me/theorems/dfc6100e-7e58-40e2-978d-c3597731ccef
-- title:
--   Import context: Probability/Product
-- statement:
--   This bundle retains the import context of the source module `FunctionalInequalities.Probability.Product` in the modular KLS dependency graph. It adds no new mathematical declarations. Substantive statements and proofs are represented by separate theorem nodes.
--
--   It also directly imports the external prerequisite modules `Mathlib.Probability.Moments.Variance`, `Mathlib.Probability.Independence.Integration`, and `Mathlib.MeasureTheory.Constructions.Pi`.
--
--   **Original module imports**
--
--   ```lean
--   import Mathlib.Probability.Moments.Variance
--   import Mathlib.Probability.Independence.Integration
--   import Mathlib.MeasureTheory.Constructions.Pi
--   ```
--
--   **Module navigation**
--
--   Theorems in source order:
--
--   - [`lintegral_pi_prod_fin`](https://prove2.me/theorems/dd8d5725-3056-4089-9664-4a524cef8983)
--   - [`pi_normalizedSum_moments`](https://prove2.me/theorems/b953108f-0212-45af-8dae-b7d86bea1cca)
--   - [`integral_mul_comp_eval_pi`](https://prove2.me/theorems/7afa925f-6149-4bb2-9bfb-e81e00f6f27f)
--   - [`integral_normalizedSum_mul_comp_eval_pi`](https://prove2.me/theorems/a08deee3-1db9-4165-897d-d475c09f17b0)
--   - [`prod_add_moments`](https://prove2.me/theorems/f5585b5d-7720-411a-8489-0d9bfb7bd7e5)
--   - [`integral_prod_add_mul_eq_zero`](https://prove2.me/theorems/06ead519-d490-40d0-8b01-8870b5c2236a)
--
--   Project result: [The KLS conjecture](https://prove2.me/theorems/c4e9e57c-586c-4945-927e-7f33933f1111).
--
--   [Original module](https://github.com/human-ai-mathematics/kls-lean/blob/408915fd28eb892a7093fa5df6f6c2699e9de144/formalization/FunctionalInequalities/Probability/Product.lean) · `FunctionalInequalities.Probability.Product` · Frozen source `408915f`.
-- source:
--   Frozen KLS source: https://github.com/human-ai-mathematics/kls-lean/blob/408915fd28eb892a7093fa5df6f6c2699e9de144/formalization/FunctionalInequalities/Probability/Product.lean#L1-L295 (commit 408915fd28eb892a7093fa5df6f6c2699e9de144, module `FunctionalInequalities.Probability.Product`, import-context bundle `KLSModular_FunctionalInequalities_Probability_Product`). The line range identifies the complete original source module; this bundle preserves only its direct import context.

import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Constructions.Pi


