-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.multiplicity_conductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:54:52.652745+00:00
-- url     : https://prove2.me/submissions/1e7c4020-31ce-4861-a351-98dd9766f9ce

import Mathlib
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Theorems.hex_e4.hex_7e.Thm_GroundTheory_Global_multiplicity_finprod_asIdeal_pow
import Theorems.hex_9d.hex_d9.Thm_GroundTheory_Global_Circle_noSmallSubgroups
import Theorems.hex_98.hex_aa.Thm_GroundTheory_Global_IdeleGroup_continuous_ofFinite
import Theorems.hex_14.hex_55.Thm_GroundTheory_Global_IdeleGroup_finite_support_conductorExponentAt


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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) :
    multiplicity v.asIdeal χ.conductor = conductorExponentAt (χ.toIdele.comp ofFinite) v :=
  multiplicity_finprod_asIdeal_pow (finite_support_conductorExponentAt Circle.noSmallSubgroups _
    (χ.continuous_toIdele.comp continuous_ofFinite)) v
end GroundTheory.Global.HeckeCharacter
