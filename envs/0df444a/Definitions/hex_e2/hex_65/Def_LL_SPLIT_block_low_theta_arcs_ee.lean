-- Prove2me | Definitions.hex_e2.hex_65.Def_LL_SPLIT_block_low_theta_arcs_ee
-- name    : LL_SPLIT_block_low_theta_arcs_ee
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:03:04.924192+00:00
-- url     : https://prove2.me/theorems/e265672b-3ae8-59c2-81eb-cf06ebefcfc4
-- title:
--   $e(x)=e^{2\pi i x}$
-- statement:
--   For real $x$, $e(x)=\exp(2\pi i x)$ as a complex number.

import Mathlib

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex

noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

end

end LL_SPLIT_block_low_theta_arcs


