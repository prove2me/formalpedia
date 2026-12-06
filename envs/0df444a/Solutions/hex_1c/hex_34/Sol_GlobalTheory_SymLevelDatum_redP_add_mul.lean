-- Prove2me | solution 1 for GlobalTheory.SymLevelDatum.redP_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:20.221485+00:00
-- url     : https://prove2.me/submissions/7b758bc9-811c-4546-af32-c30c062ad3d1

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmall
import Theorems.hex_56.hex_01.Thm_GlobalTheory_SymLevelDatum_intAt_add_iff
import Theorems.hex_1f.hex_35.Thm_GlobalTheory_SymLevelDatum_intAt_natCast
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_1e.hex_fe.Thm_Formalism_L2_Col_reduction_eq_zero_of_not_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory
open GlobalTheory.SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
omit [StarRing E]
namespace GlobalTheory.SymLevelDatum
theorem _root_.solution (hP : (q : 𝓞 E) ∈ P.asIdeal) (a : E) {b : E} (hb : IntAt P b) :
    redP P (a + q * b) = redP P a := by
  have hqb := (intAt_natCast P q).mul hb
  by_cases ha : IntAt P a
  · have : redP P (q : E) = 0 := by
      have := reduction_coe P (q : 𝓞 E)
      rw [map_natCast (algebraMap (𝓞 E) E)] at this
      rw [this, Ideal.Quotient.eq_zero_iff_mem.2 hP]
    rw [reduction_add ha hqb, reduction_mul (intAt_natCast P q) hb, this, zero_mul, add_zero]
  · rw [reduction_eq_zero_of_not_integral P ha, reduction_eq_zero_of_not_integral P (by rwa [intAt_add_iff P hqb])]
end GlobalTheory.SymLevelDatum
