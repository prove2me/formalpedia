-- Prove2me | solution 3 for GlobalTheory.AlgWtHW.not_mem_filter_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:48:40.38935+00:00
-- url     : https://prove2.me/submissions/507b1e7c-defd-4a9b-8e86-e11b2e473609

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolynomialRepGLComplexAlgebraicWeightEvalPointStatement
import Definitions.hex_84.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicWeightSpanTranslatesFactorCommutantStatement
import Definitions.hex_0b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominanceOrderLEOfMemSpanWeightVectorsDominatedBStatement
import Definitions.hex_3d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemSpanLowerWeightsOfBorelEigenvectorStatement
import Definitions.hex_ee.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTorusWeightOfPolyRepCompSwapStatement
import Definitions.hex_b5.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBorelEigenvectorOfPolynomialRepGLComplexStatement
import Definitions.hex_f6.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicWeightPolyMatrixChangeOfBasisStatement
import Definitions.hex_47.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightHighestWeightExistsUniqueAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.AlgWtHW
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField Finset
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (i : Fin n) : i ∉ univ.filter (fun j : Fin n => (j : ℕ) < i) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
