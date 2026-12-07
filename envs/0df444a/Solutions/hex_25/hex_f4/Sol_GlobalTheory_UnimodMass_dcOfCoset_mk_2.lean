-- Prove2me | solution 2 for GlobalTheory.UnimodMass.dcOfCoset_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:13:46.881309+00:00
-- url     : https://prove2.me/submissions/0a4f0266-8e75-40af-a147-26ad8707132e

import Mathlib
import Definitions.hex_c6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDcOfCover
import Definitions.hex_9f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubleCosetMassEqRelIndexMulMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnimodMass
variable {G : Type*} [Group G]
theorem solution (Γ W K : Subgroup G) (t : G) (k : K) :
    dcOfCoset Γ W K t (k : K ⧸ W.subgroupOf K) = Quotient.mk (dcSetoid Γ W) (t * k) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
