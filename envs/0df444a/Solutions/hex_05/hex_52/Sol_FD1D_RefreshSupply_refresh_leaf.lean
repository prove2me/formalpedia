-- Prove2me | solution 1 for FD1D.RefreshSupply.refresh_leaf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:24:14.920274+00:00
-- url     : https://prove2.me/submissions/951cd2fb-ed0d-4830-92f3-49459e24fa50

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.RefreshSupply
namespace FD1D.RefreshSupply
theorem _root_.solution {L m : ℕ}
    (initial replenishment : RefreshSupply L m) (k : ℕ) :
    (initial.refresh replenishment k).leaf =
      refreshAssignment initial.leaf replenishment.leaf k :=
  rfl
end FD1D.RefreshSupply
