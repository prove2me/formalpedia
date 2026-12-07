-- Prove2me | Definitions.hex_58.hex_b8.Def_OnlineBudgetAlloc_deltaMid
-- name    : OnlineBudgetAlloc_deltaMid
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-11-06T12:34:11.678078+00:00
-- url     : https://prove2.me/theorems/58b811a1-bd86-4283-9c3b-063f0b6f9c6b
-- title:
--   Total expected change in the middle phase $\Delta_{\mathrm{mid}}$
-- statement:
--   For a deterministic online algorithm on $D_{N,d}$, $\Delta_{\mathrm{mid}}$ is the total expected sum of $\Delta_t$ over the middle phase:
--   $$
--   \Delta_{\mathrm{mid}} = \mathbb E_{D_{N,d}}\Bigl[\sum_{g} \bigl(\Delta_{t_g} + \Delta_{t_g+1} + \Delta_{t_g+2}\bigr)\Bigr],
--   $$
--   where $t_g, t_g+1, t_g+2$ are the three items of round $g$. Lemma 8 shows that $\Delta_{\mathrm{mid}}$ is smaller, by a constant fraction of $N$, than the integral $\int_R^M F$ it replaces in the classical bound.
-- source:
--   Panigrahi, Zhang, The Competitive Ratio of Online Budgeted Allocation is Strictly Smaller than 1-1/e, arXiv:2610.41136 (held version, sha256 913d8f02…), §3.4, p.6 (after eq. (5))

import Mathlib
import Definitions.hex_19.hex_b0.Def_OnlineBudgetAlloc_Instance
import Definitions.hex_70.hex_0e.Def_OnlineBudgetAlloc_revenue
import Definitions.hex_2a.hex_e4.Def_OnlineBudgetAlloc_DetAlg
import Definitions.hex_d5.hex_29.Def_OnlineBudgetAlloc_Seed
import Definitions.hex_c3.hex_84.Def_OnlineBudgetAlloc_PartitionRule
import Definitions.hex_30.hex_5f.Def_OnlineBudgetAlloc_inputD
import Definitions.hex_2d.hex_c6.Def_OnlineBudgetAlloc_vcap
import Definitions.hex_a7.hex_fd.Def_OnlineBudgetAlloc_Hscale
import Definitions.hex_2c.hex_f8.Def_OnlineBudgetAlloc_deltaD
import Definitions.hex_7f.hex_b8.Def_OnlineBudgetAlloc_expD

namespace OnlineBudgetAlloc

/-- `∆_mid`: "the total expected sum of ∆t for the entire middle phase" (Panigrahi–Zhang, *The Competitive Ratio of Online Budgeted Allocation is Strictly Smaller than 1-1/e*, arXiv:2610.41136 (held version, sha256 913d8f02…), §3.4, p.6), for
the deterministic online algorithm `A` on `D_{N,d}`. -/
noncomputable def deltaMid {N d : ℕ} (part : PartitionRule N d) (A : DetAlg N) : ℝ :=
  expD (fun s : Seed N d => ∑ g : Fin (numGroups N d), ∑ c : Fin 3, deltaD part A s (midItem g c))

end OnlineBudgetAlloc


