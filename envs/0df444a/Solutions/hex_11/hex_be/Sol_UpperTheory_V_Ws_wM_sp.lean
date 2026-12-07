-- Prove2me | solution 1 for UpperTheory.V.Ws.wM_sp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T09:20:20.808318+00:00
-- url     : https://prove2.me/submissions/5333488a-741f-4ec5-a450-a61c4f7f5045

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {R R' : Type} [CommRing R] [CommRing R']
theorem solution (pr : Bool) : IsGSp 1 (wM R pr) := by
  unfold UpperTheory.V.GradeZeroInterpolatingElement.IsGSp
  cases pr <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [UpperTheory.V.Ws.wM, UpperTheory.V.GradeZeroInterpolatingElement.adj, UpperTheory.V.GradeZeroInterpolatingElement.sgn, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
