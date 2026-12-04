-- Prove2me | solution 1 for GlobalTheory.ClassPet.relIndex_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:45:01.800578+00:00
-- url     : https://prove2.me/submissions/d38d7cf8-a918-4460-b74b-3bc1514545e8

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Definitions.hex_7b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRationalConjMemBoundedCompact
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIndexConj
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxCompactUnitaryConjRelIndexEqStatement
import Definitions.hex_18.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevel
import Definitions.hex_3c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPetersson
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ)
namespace GlobalTheory.ClassPet
theorem _root_.solution {K U : Subgroup (GAf L n)} (h : GAf L n) (hKU : K ≤ U)
    (hK' : K.map (MulAut.conj h⁻¹).toMonoidHom ≤ U)
    (huni : (U.map (MulAut.conj h⁻¹).toMonoidHom).relIndex U = U.relIndex (U.map (MulAut.conj h⁻¹).toMonoidHom)) :
    (K.map (MulAut.conj h⁻¹).toMonoidHom).relIndex U = K.relIndex U := by
  set c := (MulAut.conj h⁻¹).toMonoidHom
  have hinj : Function.Injective c := (MulAut.conj h⁻¹).injective
  have h1 : (K.map c).relIndex (U.map c) = K.relIndex U := Subgroup.relIndex_map_map_of_injective K U hinj
  have hle : K.map c ≤ U ⊓ U.map c := le_inf hK' (Subgroup.map_mono hKU)
  have e1 := Subgroup.relIndex_mul_relIndex _ _ _ hle (inf_le_left : U ⊓ U.map c ≤ U)
  have e2 := Subgroup.relIndex_mul_relIndex _ _ _ hle (inf_le_right : U ⊓ U.map c ≤ U.map c)
  rw [Subgroup.inf_relIndex_left] at e1
  rw [Subgroup.inf_relIndex_right] at e2
  rw [← e1, huni, e2, h1]
end GlobalTheory.ClassPet
