-- Prove2me | solution 1 for GlobalTheory.TwInputs.EigModel.heckeVal_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:23:32.841351+00:00
-- url     : https://prove2.me/submissions/63948ebb-4b4e-414c-b298-cf5a96e52bc9

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTripleForOfOff
import Definitions.hex_49.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MeetsReferenceOfMeetsAll
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.EigModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory.Triple (heckeVal satake muBase)
variable {D : D7}
theorem solution (μ δ : HChar D.host.E) (π : D.naut.CG D.R.r) (k : ℕ) (P : PlE D.host) :
    heckeVal (μ * δ) π k P = (((δ.val P : ℂˣ) : ℂ)⁻¹) ^ k * heckeVal μ π k P := by
  have e : satake (μ * δ) π P = (satake μ π P).map fun a => ((δ.val P : ℂˣ) : ℂ)⁻¹ • a := by
    rw [satake, satake, Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [HChar.val_mul, Units.val_mul, mul_inv, Function.comp_apply, smul_eq_mul]
    ring
  rw [heckeVal, heckeVal, e, ← Multiset.pow_smul_esymm, smul_eq_mul]
  ring
