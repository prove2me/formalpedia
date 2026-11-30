-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.finiteTestFun_eq_zero_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:34:22.751212+00:00
-- url     : https://prove2.me/submissions/d6a8e123-943e-4397-a2c1-2fd2cb1efc13

import Mathlib
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Theorems.hex_48.hex_fc.Thm_GroundTheory_Global_HeckeCharacter_finiteTest_eq_zero_of_dvd
import Theorems.hex_f0.hex_1e.Thm_GroundTheory_Global_HeckeCharacter_hasFiniteMulSupport_finiteTest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {x : FiniteAdeleRing (𝓞 K) K} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ χ.conductor) (hx : Valued.v (x v) ≠ 1) : χ.finiteTestFun x = 0 :=
  finprod_eq_zero _ v (χ.finiteTest_eq_zero_of_dvd hv hx) (χ.hasFiniteMulSupport_finiteTest x)
end GroundTheory.Global.HeckeCharacter
