-- Prove2me | Definitions.hex_33.hex_64.Def_LL_Burst9MatrixR2_integralMatrix
-- name    : LL_Burst9MatrixR2_integralMatrix
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-21T04:38:43.342934+00:00
-- url     : https://prove2.me/theorems/3364f165-ae9c-44c3-9054-60ee95dfd70b
-- title:
--   Wu's Section 7 integral matrix $a_{i,j}$
-- statement:
--   Entry $(i,j)$, with both indices from 0, is the interval integral $\int_{\mathrm{grid}(j)}^{\mathrm{grid}(j+1)}\mathrm{tableKernel}(i,t)\,dt$, which is Wu's $a_{i+1,j+1}=\int_{s_j}^{s_{j+1}}\Xi(t;s_{i+1})\,dt$ from displays 7.1 and 7.2. As a Bochner integral it is 0 if the kernel is not integrable on that cell.

import Mathlib
import Definitions.hex_6e.hex_b0.Def_LL_Burst9MatrixR2_grid
import Definitions.hex_d0.hex_42.Def_LL_Burst9MatrixR2_tableKernel

namespace LL_Burst9MatrixR2

noncomputable section

open Finset

def integralMatrix (i j : Fin 9) : ℝ :=
  ∫ t in grid ⟨j.val, by omega⟩..grid ⟨j.val + 1, by omega⟩,
    tableKernel i t

end

end LL_Burst9MatrixR2


