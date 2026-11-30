-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.valued_le_one_of_finiteTestFun_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:42.333636+00:00
-- url     : https://prove2.me/submissions/29bc4316-b1c2-43a6-9d68-8e1977112677

import Mathlib
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Theorems.hex_bb.hex_df.Thm_GroundTheory_Global_HeckeCharacter_finiteTestFun_eq_zero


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
theorem _root_.solution {x : FiniteAdeleRing (𝓞 K) K}
    (hx : χ.finiteTestFun x ≠ 0) (v : HeightOneSpectrum (𝓞 K)) : Valued.v (x v) ≤ 1 := by
  by_contra h
  exact hx (χ.finiteTestFun_eq_zero (not_le.1 h))
end GroundTheory.Global.HeckeCharacter
