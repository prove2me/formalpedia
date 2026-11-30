-- Prove2me | Definitions.hex_01.hex_ff.Def_KLSModular_FunctionalInequalities_KLS_BKL_Suspension_Cumulant
-- name    : KLSModular_FunctionalInequalities_KLS_BKL_Suspension_Cumulant
-- status  : Definition
-- author  : @Lazyfill
-- created : 2026-10-25T17:09:05.921464+00:00
-- url     : https://prove2.me/theorems/01ff1334-f332-41dc-ab58-0fb2ead9dd7b
-- title:
--   Import context: KLS/BKL/Suspension/Cumulant
-- statement:
--   This bundle retains the import context of the source module `FunctionalInequalities.KLS.BKL.Suspension.Cumulant` in the modular KLS dependency graph. It adds no new mathematical declarations. Substantive statements and proofs are represented by separate theorem nodes.
--
--   Its direct project prerequisite modules are `FunctionalInequalities.KLS.BKL.Suspension.Law`, `FunctionalInequalities.Probability.Product`, and `FunctionalInequalities.Analysis.Tensor.Coefficients`.
--
--   **Original module imports**
--
--   ```lean
--   import FunctionalInequalities.KLS.BKL.Suspension.Law
--   import FunctionalInequalities.Probability.Product
--   import FunctionalInequalities.Analysis.Tensor.Coefficients
--   ```
--
--   **Module navigation**
--
--   Direct project imports: [`KLS/BKL/Suspension/Law`](https://prove2.me/theorems/3aa21ca1-97e4-4f56-86c5-3a01d28b38f3), [`Probability/Product`](https://prove2.me/theorems/dfc6100e-7e58-40e2-978d-c3597731ccef), [`Analysis/Tensor/Coefficients`](https://prove2.me/theorems/88ad50f9-51e6-4e95-905e-5bcdc077739f).
--
--   Theorems in source order:
--
--   - [`sum_sq_cumulant_ge_of_entries`](https://prove2.me/theorems/2c0417e5-0964-49ff-aaed-cde1424459aa)
--   - [`lintegral_exp_inner_jointLaw`](https://prove2.me/theorems/ca4eae99-414a-4309-a1fd-64651f80b00f)
--   - [`joint_integrability_factorization`](https://prove2.me/theorems/62722319-aff7-42a5-ab4b-17e27bbeed8e)
--   - [`logLaplace_jointLaw_factorization`](https://prove2.me/theorems/d7decbed-2d29-44e0-9116-1fd9deec5adb)
--   - [`exists_f_abs_exponential_moment`](https://prove2.me/theorems/fe683760-0019-4c41-91b0-97d1cf8c50c3)
--   - [`exists_graph_norm_moment_of_local_moments`](https://prove2.me/theorems/8a8ce263-41ce-4c1c-a341-699721b9b1dc)
--
--   Project result: [The KLS conjecture](https://prove2.me/theorems/c4e9e57c-586c-4945-927e-7f33933f1111).
--
--   [Original module](https://github.com/human-ai-mathematics/kls-lean/blob/408915fd28eb892a7093fa5df6f6c2699e9de144/formalization/FunctionalInequalities/KLS/BKL/Suspension/Cumulant.lean) · `FunctionalInequalities.KLS.BKL.Suspension.Cumulant` · Frozen source `408915f`.
-- source:
--   Frozen KLS source: https://github.com/human-ai-mathematics/kls-lean/blob/408915fd28eb892a7093fa5df6f6c2699e9de144/formalization/FunctionalInequalities/KLS/BKL/Suspension/Cumulant.lean#L1-L638 (commit 408915fd28eb892a7093fa5df6f6c2699e9de144, module `FunctionalInequalities.KLS.BKL.Suspension.Cumulant`, import-context bundle `KLSModular_FunctionalInequalities_KLS_BKL_Suspension_Cumulant`). The line range identifies the complete original source module; this bundle preserves only its direct import context.

import Definitions.hex_3a.hex_a2.Def_KLSModular_FunctionalInequalities_KLS_BKL_Suspension_Law
import Definitions.hex_df.hex_c6.Def_KLSModular_FunctionalInequalities_Probability_Product
import Definitions.hex_88.hex_ad.Def_KLSModular_FunctionalInequalities_Analysis_Tensor_Coefficients


