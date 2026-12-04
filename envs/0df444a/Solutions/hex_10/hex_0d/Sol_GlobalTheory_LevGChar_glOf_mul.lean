-- Prove2me | solution 1 for GlobalTheory.LevGChar.glOf_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:29:59.47263+00:00
-- url     : https://prove2.me/submissions/b66f7c7e-d87c-499c-9361-d348bf3b94b2

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
import Theorems.hex_e4.hex_26.Thm_Formalism_L2_NX_glOf_val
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
open GlobalTheory GlobalTheory.LevGChar
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
theorem solution {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (M N : Matrix ι ι R) (hM : IsUnit M.det)
    (hN : IsUnit N.det) : NX.glOf (M * N) = NX.glOf M * NX.glOf N := by
  apply Units.ext
  rw [Units.val_mul, NX.glOf_val _ (by rw [Matrix.det_mul]; exact hM.mul hN), NX.glOf_val _ hM, NX.glOf_val _ hN]
