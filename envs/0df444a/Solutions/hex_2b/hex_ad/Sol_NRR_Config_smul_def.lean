-- Prove2me | solution 1 for NRR.Config.smul_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:18:23.593272+00:00
-- url     : https://prove2.me/submissions/b309dd34-079c-4e6d-a6d6-d8985d08e158

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace

set_option autoImplicit true
open NRR
open NRR
open NRR.Config
namespace NRR.Config
theorem _root_.solution {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Config n) :
    σ • s = relabel σ s := rfl
end NRR.Config
