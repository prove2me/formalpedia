-- Prove2me | solution 2 for Formalism.L2.PairingIndexBounds.Rec.gh_hatY_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:07:37.405373+00:00
-- url     : https://prove2.me/submissions/389af777-bf4e-45ed-917a-bdf9df5586d9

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
theorem solution (v : HeightOneSpectrum R) (Y : Submodule R (Matrix m n K)) :
    (hatY v Y : Set (Matrix m n (v.adicCompletion K))) = closure (matI v '' (Y : Set (Matrix m n K))) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
