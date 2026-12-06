-- Prove2me | solution 1 for GlobalTheory.AlgWtF.DDHw.dd_hw_unique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:42:09.95004+00:00
-- url     : https://prove2.me/submissions/65ce5d4d-b345-476e-b4fb-bef8b8e871d7

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_6b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NablaSqUpperEigenvectorWeightEqHighestStatement
import Definitions.hex_f8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSpecialisationCoefficientSpaceToDualWeylStatement
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HighestWeightDoubleDualUpperTriangularEigenvectoStatement
import Definitions.hex_33.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HighestWeightDoubleDualCoefficientSpaceUnique
import Theorems.hex_fc.hex_0f.Thm_GlobalTheory_T_exists_specialisation_coefficientSpace_to_dualWeyl
import Theorems.hex_f7.hex_ef.Thm_GlobalTheory_T_highestWeight_doubleDual_upperTriangular_eigenvector
import Theorems.hex_f1.hex_28.Thm_GlobalTheory_T_nablaSq_upperEigenvector_weight_eq_highest
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
open GlobalTheory GlobalTheory.AlgWtF GlobalTheory.AlgWtF.DDHw
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (ι : Type) [Fintype ι] (K : Type) [Field K] [CharZero K]
    (emb : ι → L →+* K) (lam : ι → DomWeight n), GlobalTheory.AlgWtF.CMDist emb → ∀ (τ₀ : ι) (mu : Fin n → ℤ),
      NX.HWAtF (IsCMField.complexConj L : L →+* L) (GlobalTheory.AlgWtF.wtRepF emb lam).dual (emb τ₀) mu → mu = (lam τ₀).w := by
  intro L _ _ _ n ι _ K _ _ emb lam hd τ₀ mu h
  classical
  haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨w, hwV, hw0, hB⟩ := GlobalTheory.T.highestWeight_doubleDual_upperTriangular_eigenvector L n ι K emb lam hd τ₀ mu h
  obtain ⟨φ, hφ0, hφV, hφA⟩ := GlobalTheory.T.exists_specialisation_coefficientSpace_to_dualWeyl K n ι lam τ₀ w hwV hw0
  refine GlobalTheory.T.nablaSq_upperEigenvector_weight_eq_highest K n (lam τ₀) mu (φ w) (hφV w hwV) hφ0 fun B hBt => ?_
  have hc0 : detPow K n B (lam τ₀).detShift ≠ 0 := by
    rw [detPow]; exact Units.ne_zero _
  rw [sqAct, ← hφA, hB B hBt, map_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
