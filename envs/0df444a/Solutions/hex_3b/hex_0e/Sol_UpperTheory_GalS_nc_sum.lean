-- Prove2me | solution 1 for UpperTheory.GalS.nc_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:33.054346+00:00
-- url     : https://prove2.me/submissions/02c6c93c-1969-46cb-95de-0ba38320c257

import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_f3.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Transported
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Theorems.hex_54.hex_68.Thm_UpperTheory_GalS_tm_sum
import Theorems.hex_8e.hex_03.Thm_UpperTheory_GalS_sqf_sum
import Theorems.hex_8f.hex_5c.Thm_UpperTheory_GalN_exists_inv_unr
import Theorems.hex_32.hex_17.Thm_UpperTheory_Lit_Car_eq_pow_of_mul
import Theorems.hex_15.hex_e0.Thm_UpperTheory_Lit_Car_inePol_char_unr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
open UpperTheory.Lit.Car (eq_pow_of_mul inePol_char_unr)
open UpperTheory.GalN (RelA CuspA exists_inv_unr)
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
namespace UpperTheory.GalS
theorem _root_.solution (hLP : TieLP N A) {w : PlE H} (y y' : A.LP w) (h : Nc N A (A.lpSum y y')) : Nc N A y ∧ Nc N A y' :=
  ⟨⟨((tm_sum hLP _ _).1 h.1).1, ((A.monomial_sum_iff _ _).1 h.2.1).1, (sqf_sum hLP _ _ h.2.2).1⟩,
    ⟨((tm_sum hLP _ _).1 h.1).2, ((A.monomial_sum_iff _ _).1 h.2.1).2, (sqf_sum hLP _ _ h.2.2).2⟩⟩
end UpperTheory.GalS
