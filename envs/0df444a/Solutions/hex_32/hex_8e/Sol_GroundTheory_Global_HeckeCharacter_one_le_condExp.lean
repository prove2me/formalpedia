-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.one_le_condExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:35:52.652263+00:00
-- url     : https://prove2.me/submissions/8a07a06c-aa29-4cdb-b54e-13d490a6953b

import Mathlib
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Theorems.hex_d2.hex_51.Thm_GroundTheory_Global_HeckeCharacter_condExp_eq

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
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal ∣ χ.conductor) :
    1 ≤ χ.condExp v := by
  rw [condExp_eq]
  exact_mod_cast multiplicity_pos_of_dvd hv
end GroundTheory.Global.HeckeCharacter
