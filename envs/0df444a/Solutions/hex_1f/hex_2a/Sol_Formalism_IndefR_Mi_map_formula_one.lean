-- Prove2me | solution 1 for Formalism.IndefR.Mi.map_formula_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:49:03.010797+00:00
-- url     : https://prove2.me/submissions/97b30d73-af98-4a35-9ba0-fa04e47aa32c

import Definitions.hex_69.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_FrameMatEqGlobal
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_e6.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_Continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Mi
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {D : D7} {A T : HSp D} {ι : A.V →ₗ[D.host.E] T.V} {s : GA D A →* GA D T}
set_option maxHeartbeats 1000000
namespace Formalism.IndefR.Mi
theorem _root_.solution {R : Type*} [CommRing R] (φ : AE D →+* R) (hι : HSpace.IsIsomEmb A T ι) (h : GA D A)
    (hh : (mt A h).map φ = 1) :
    ((frameMat T A ι).map (incA D) * mt A h * (embP' A T ι).map (incA D) +
      (1 - (frameMat T A ι * embP' A T ι).map (incA D))).map φ = 1 := by
  have e : ((frameMat T A ι).map (incA D) * mt A h * (embP' A T ι).map (incA D)).map φ =
      ((frameMat T A ι * embP' A T ι).map (incA D)).map φ := by
    rw [Matrix.map_mul, Matrix.map_mul, hh, Matrix.mul_one, Matrix.map_mul (f := incA D), Matrix.map_mul]
  rw [Matrix.map_add _ (map_add φ), e, Matrix.map_sub _ (map_sub φ), Matrix.map_one _ (map_zero φ) (map_one φ),
    add_sub_cancel]
end Formalism.IndefR.Mi
