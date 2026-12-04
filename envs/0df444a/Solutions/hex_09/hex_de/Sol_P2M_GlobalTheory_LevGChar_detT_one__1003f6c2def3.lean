-- Prove2me | solution 1 for P2M_GlobalTheory_LevGChar_detT_one__1003f6c2def3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:48:44.849115+00:00
-- url     : https://prove2.me/submissions/7bf16e7a-8764-442b-bd6d-1a8e1ce87f3d

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces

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
namespace GlobalTheory.LevGChar
theorem _root_.solution {K : Type} [CommRing K] (r : ℕ) : NX.detT r (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  unfold NX.detT
  rw [Matrix.submatrix_one _ Subtype.val_injective, Matrix.det_one]
end GlobalTheory.LevGChar
