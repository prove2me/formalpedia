-- Prove2me | solution 3 for GroundTheory.Global.AdeleBaseChange.continuous_localCoord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:34:39.396805+00:00
-- url     : https://prove2.me/submissions/c4c0c3b8-33d9-4e29-aa9c-0d6e2696a618

import Mathlib
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_2a.hex_2b.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField TensorProduct Module Filter Topology
open scoped RestrictedProduct
noncomputable section
open GroundTheory.Global.AdeleBaseChange
open SemiLocal
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K L)
omit [Fintype ι] [DecidableEq ι]
theorem solution (v : HeightOneSpectrum (𝓞 K)) (i : ι) :
    Continuous (localCoord b v i) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold localCoord; first | fun_prop | continuity | measurability | simp_all | aesop)
