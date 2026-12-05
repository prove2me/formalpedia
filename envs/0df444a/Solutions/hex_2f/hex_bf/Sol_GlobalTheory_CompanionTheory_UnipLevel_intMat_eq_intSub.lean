-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnipLevel.intMat_eq_intSub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:36:21.685045+00:00
-- url     : https://prove2.me/submissions/90650288-1c46-4ca6-8a48-0c1698cdf442

import Mathlib
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_a3.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousBlkOneVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnipLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution (a b : ℕ) (w : Pl E) : intMat a b w = intSub a b w := by
  refine le_antisymm ((Subgroup.closure_le _).2 fun X hX => hX) fun X hX => Subgroup.subset_closure hX
