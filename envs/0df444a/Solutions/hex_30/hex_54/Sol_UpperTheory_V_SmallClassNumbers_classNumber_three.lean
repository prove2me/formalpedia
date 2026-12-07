-- Prove2me | solution 1 for UpperTheory.V.SmallClassNumbers.classNumber_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:32:10.982161+00:00
-- url     : https://prove2.me/submissions/bad47b05-285e-4226-a4c2-2067f7ad5879

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_ea.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SplittingFieldIsoQuadratic
import Definitions.hex_b3.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_KstarRam
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_2c.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_ClassNumberThree
import Theorems.hex_6d.hex_4e.Thm_UpperTheory_V_HV_kstar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
open UpperTheory UpperTheory.V UpperTheory.V.SmallClassNumbers
namespace UpperTheory.V.SmallClassNumbers
theorem _root_.solution : classNumber (Kstar 3) = 1 := by
  obtain ⟨hd, himag, hquad, -⟩ := kstar 3 Nat.prime_three (by norm_num)
  rw [classNumber_eq_one_iff]
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  have h1 : InfinitePlace.nrComplexPlaces (Kstar 3) = 1 := by
    have := IsTotallyComplex.finrank (K := Kstar 3)
    omega
  rw [hd, h1, hquad]
  have := Real.pi_gt_three
  norm_num [Nat.factorial]
  nlinarith
end UpperTheory.V.SmallClassNumbers
