-- Prove2me | solution 1 for SquareMaximality.Rectangle.Kernel.kernel_monotoneOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:58:14.759442+00:00
-- url     : https://prove2.me/submissions/75528e2e-83e3-4c65-aa75-dd999d0f02a4

import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Theorems.hex_31.hex_84.Thm_SquareMaximality_Rectangle_Kernel_kernel_strictMonoOn

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Kernel
open Set
open Concrete
namespace SquareMaximality.Rectangle.Kernel
theorem _root_.solution : MonotoneOn kernel (Icc (0 : ℝ) 1) :=
  kernel_strictMonoOn.monotoneOn
end SquareMaximality.Rectangle.Kernel
