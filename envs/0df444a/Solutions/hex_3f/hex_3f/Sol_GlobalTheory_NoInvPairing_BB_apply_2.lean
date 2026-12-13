-- Prove2me | solution 2 for GlobalTheory.NoInvPairing.BB_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:27.781955+00:00
-- url     : https://prove2.me/submissions/c5f1ae32-8e6e-4b33-a208-555529dfef82

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_61.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantPairingSmallerFockSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NoInvPairing
variable {p q r s : ℕ} {T₂ : GrpData r s}
variable (R : DSRep T₂)
theorem solution (P : Pol p q r s) (y : R.HK.V) : BB R P y = Ly R y P := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
