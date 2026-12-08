-- Prove2me | solution 2 for HodgeComputer.SymmetricSexticResidual.Proof.localQ5_q5q7_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:33:36.110874+00:00
-- url     : https://prove2.me/submissions/029b812d-c8c1-48d1-a8d7-b13875b5251d

import Definitions.hex_2c.hex_7c.Def_HodgeComputerSSR_Q5Weights
set_option autoImplicit false
theorem solution :
    SymmetricSexticResidual.LocalResidueQ5.checkQ5Q7Chunk (-14) 10 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
