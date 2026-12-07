-- Prove2me | solution 2 for Formalism.L2.PairingIndexBounds.Rec.gh_mem_sMod_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:07:38.088608+00:00
-- url     : https://prove2.me/submissions/cc8b6d33-dd1f-4695-97f7-d43f913da17b

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {m n : Type}
theorem solution (k : K) (Y : Submodule R (Matrix m n K)) (y : Matrix m n K) :
    y ∈ sMod k Y ↔ ∃ z ∈ Y, k • z = y := by 
  first | exact Iff.rfl | rfl | simp
