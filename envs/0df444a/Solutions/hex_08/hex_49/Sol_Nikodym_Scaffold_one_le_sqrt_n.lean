-- Prove2me | solution 1 for Nikodym.Scaffold.one_le_sqrt_n
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:39:31.404339+00:00
-- url     : https://prove2.me/submissions/bd175d02-8208-48fe-947d-562a2fcec8f9

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {n k : ℕ} {ρ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (hn1 : 1 ≤ n) : 1 ≤ Real.sqrt n :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hn1)
end Nikodym.Scaffold
