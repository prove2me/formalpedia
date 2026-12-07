-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.JacobiGeneralCore.qPochhammer_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:51:52.000867+00:00
-- url     : https://prove2.me/submissions/d607cd06-ef7f-478d-a134-db1684603205

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Defs.Filter
import Definitions.hex_af.hex_0b.Def_QEC_Coding_ExpanderCodes_JacobiGeneralCore_Defs
set_option autoImplicit false
open Finset Filter
open scoped Topology
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.JacobiGeneralCore
variable {R : Type*}
theorem solution [CommRing R] (a q : R) : qPochhammer a q 0 = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
