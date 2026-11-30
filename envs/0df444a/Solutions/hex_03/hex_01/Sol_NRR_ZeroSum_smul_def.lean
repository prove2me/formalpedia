-- Prove2me | solution 1 for NRR.ZeroSum.smul_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:29.964865+00:00
-- url     : https://prove2.me/submissions/daea22dc-e9de-4990-b627-851c9818a98b

import Mathlib
import Definitions.hex_c9.hex_57.Def_NRR_Representation_ZeroSum

set_option autoImplicit true
open NRR
variable {n : ℕ}
namespace NRR
namespace ZeroSum
theorem _root_.solution (σ : Equiv.Perm (Fin n)) (v : ZeroSum n) :
    σ • v = ZeroSum.relabel σ v := rfl
end ZeroSum
end NRR
