-- Prove2me | solution 1 for NRR.Config.action_free
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:19:06.436127+00:00
-- url     : https://prove2.me/submissions/0cd920a3-b72b-4488-88b9-4ba75044c062

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Theorems.hex_1d.hex_6a.Thm_NRR_Config_smul_eq_self_imp

set_option autoImplicit true
open NRR
open NRR
open NRR.Config
namespace NRR.Config
theorem _root_.solution (n : ℕ) {σ : Equiv.Perm (Fin n)} {p : Config n} (h : σ • p = p) : σ = 1 :=
  smul_eq_self_imp σ p h
end NRR.Config
