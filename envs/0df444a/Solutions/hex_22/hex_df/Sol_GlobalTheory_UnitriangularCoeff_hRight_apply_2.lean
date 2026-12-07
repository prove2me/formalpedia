-- Prove2me | solution 2 for GlobalTheory.UnitriangularCoeff.hRight_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:33:24.10471+00:00
-- url     : https://prove2.me/submissions/798a8604-8a86-4a3f-a53d-e98a5662dc4e

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_de.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagDualBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriangularCoeff
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
theorem solution (x y : Fin n → R ⊗[F] E) : hRight R σ J x y = hR R σ J x y := by 
  rfl
