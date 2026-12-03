-- Prove2me | solution 1 for UpperTheory.V.Pr.Thick.local_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T21:02:49.746026+00:00
-- url     : https://prove2.me/submissions/0fd846a4-02e8-4924-9998-278f95f2c97e

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr UpperTheory.V.Pr.Thick
namespace UpperTheory.V.Pr.Thick
theorem _root_.solution {B R : Type} [CommRing B] [IsLocalRing B] [CommRing R] [IsLocalRing R]
    [Finite (ResidueField R)] (f : B →+* R) : ∀ a ∈ maximalIdeal B, f a ∈ maximalIdeal R := by
  classical
  intro a ha
  by_contra hfa
  letI := Fintype.ofFinite (ResidueField R)
  have hne : residue R (f a) ≠ 0 := by
    rwa [Ne, IsLocalRing.residue_eq_zero_iff]
  have hq := FiniteField.pow_card_sub_one_eq_one _ hne
  have hpos : 0 < Fintype.card (ResidueField R) - 1 := by
    have := Fintype.one_lt_card (α := ResidueField R)
    omega
  have hu : IsUnit (1 - a ^ (Fintype.card (ResidueField R) - 1)) := by
    apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
    exact (IsLocalRing.mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ ha _ hpos)
  have := hu.map ((residue R).comp f)
  simp [map_sub, map_pow, hq] at this
end UpperTheory.V.Pr.Thick
