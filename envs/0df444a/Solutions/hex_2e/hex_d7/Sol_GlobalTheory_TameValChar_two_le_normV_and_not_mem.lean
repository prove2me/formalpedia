-- Prove2me | solution 1 for GlobalTheory.TameValChar.two_le_normV_and_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:46:53.543977+00:00
-- url     : https://prove2.me/submissions/04b2361a-4ad0-4139-9467-3d2595db5a42

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_9d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenKerCharWildEqOneOfPowEqOneStatement
import Definitions.hex_36.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowJointStatement
import Definitions.hex_06.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInertiaTameCharPrimitiveRootOfUniformizerRStatement
import Definitions.hex_d5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjInertiaTameCharOtherPlaceStatement
import Definitions.hex_10.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsZetaPowCloseToUnitZpowStatement
import Definitions.hex_e4.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameValuesGaloisCharFormResidueUnitCharacter
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TameValChar
namespace GlobalTheory.TameValChar
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)),
    2 ≤ Formalism.ConjugateSelfDual.normV P ∧ (((Formalism.ConjugateSelfDual.normV P - 1 : ℕ) : ℕ) : 𝓞 E) ∉ P.asIdeal := by
  intro E _ _ P
  classical
  have hmax : P.asIdeal.IsMaximal := P.isMaximal
  letI : Field (𝓞 E ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  haveI : Finite (𝓞 E ⧸ P.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot P.asIdeal P.ne_bot
  letI : Fintype (𝓞 E ⧸ P.asIdeal) := Fintype.ofFinite _
  have hcard : Formalism.ConjugateSelfDual.normV P = Fintype.card (𝓞 E ⧸ P.asIdeal) := by
    rw [Formalism.ConjugateSelfDual.normV, Nat.card_eq_fintype_card]
  have h2 : 2 ≤ Formalism.ConjugateSelfDual.normV P := by
    rw [hcard]; exact Fintype.one_lt_card
  refine ⟨h2, fun h => ?_⟩
  have h0 : (Ideal.Quotient.mk P.asIdeal) (((Formalism.ConjugateSelfDual.normV P - 1 : ℕ) : ℕ) : 𝓞 E) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 h
  rw [map_natCast, Nat.cast_sub (by omega), hcard, FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub,
    neg_eq_zero] at h0
  exact one_ne_zero h0
end GlobalTheory.TameValChar
