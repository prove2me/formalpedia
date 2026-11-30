-- Prove2me | Definitions.hex_a3.hex_58.Def_LL_Burst9MatrixR1_Xi1
-- name    : LL_Burst9MatrixR1_Xi1
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-21T04:21:36.955009+00:00
-- url     : https://prove2.me/theorems/a3581da6-f2bc-45c2-b08f-35ccffabc5d0
-- title:
--   Wu's kernel $\Xi_1$ of display 3.21
-- statement:
--   $\Xi_1(s,s',t)=\frac{\sigma_0(t)}{2t}\log\frac{16}{(s-1)(s'-1)}+\frac{\mathbf 1_{[s'-2,3]}(t)}{2t}\log\frac{(t+1)^2}{(s-1)(s'-1)}+\frac{\mathbf 1_{[s'-s'/s-1,\,s'-2]}(t)}{2t}\log\frac{t+1}{(s-1)(s'-1-t)}$, where the indicators are those of closed intervals, so $s'-2=\alpha_2$ and $s'-s'/s-1=\alpha_3$. Real log and division follow the conventions $\log 0=0$, $\log x=\log|x|$ for $x<0$ and $x/0=0$.

import Mathlib
import Definitions.hex_63.hex_6a.Def_LL_Burst9MatrixR1_ind
import Definitions.hex_6f.hex_68.Def_LL_Burst9MatrixR1_sigma0

namespace LL_Burst9MatrixR1

noncomputable section

open Real Set MeasureTheory
open scoped Classical

def Xi1 (s sp t : ℝ) : ℝ :=
  sigma0 t / (2 * t) * log (16 / ((s - 1) * (sp - 1))) +
  ind (sp - 2) 3 t / (2 * t) * log ((t + 1) ^ 2 / ((s - 1) * (sp - 1))) +
  ind (sp - sp / s - 1) (sp - 2) t / (2 * t) *
    log ((t + 1) / ((s - 1) * (sp - 1 - t)))

end

end LL_Burst9MatrixR1


