-- Prove2me | Definitions.hex_ec.hex_d2.Def_RamanujanLostNotebook_PartI_ch05_ch05R
-- name    : RamanujanLostNotebook_PartI_ch05_ch05R
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T06:58:24.62323+00:00
-- url     : https://prove2.me/theorems/ecd24e03-3937-45d0-904d-15857c837881
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 5: ch05R
-- statement:
--   R(a), (5.1.5), p.125, defined as a limit of canonical approximants. No value is claimed at divergent parameters. Statements establish convergence and denominator nonvanishing, rather than using the unconditional limit at a divergent input.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5.

import Mathlib
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- R(a), (5.1.5), p.125, defined as a limit of canonical approximants. No value is claimed at divergent parameters. Statements establish convergence and denominator nonvanishing, rather than using the unconditional limit at a divergent input. -/
noncomputable def ch05R (a q : ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun n : ℕ =>
    ch05P 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) n /
      ch05Q 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) n)

end RamanujanLostNotebook.PartI

end


