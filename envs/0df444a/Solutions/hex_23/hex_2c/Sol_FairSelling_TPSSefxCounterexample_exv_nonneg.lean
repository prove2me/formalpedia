-- Prove2me | solution 1 for FairSelling.TPSSefxCounterexample.exv_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:37:10.500819+00:00
-- url     : https://prove2.me/submissions/9c35abf2-a522-4a60-8fe7-d2af524ec8bd

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_35.hex_7f.Def_RequestProject_TPSSefxExamples

set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.TPSSefxCounterexample
namespace FairSelling.TPSSefxCounterexample
theorem _root_.solution : ∀ g, 0 ≤ exv g := by
  intro g; fin_cases g <;> norm_num [exv]
end FairSelling.TPSSefxCounterexample
