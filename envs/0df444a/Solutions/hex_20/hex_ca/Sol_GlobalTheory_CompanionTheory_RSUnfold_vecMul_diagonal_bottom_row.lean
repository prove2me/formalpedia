-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSUnfold.vecMul_diagonal_bottom_row
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T10:00:25.959018+00:00
-- url     : https://prove2.me/submissions/da2fb859-d6ec-425f-aa39-4de01afb7aa1

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold
variable {R : Type*} [CommRing R]
theorem solution (c : R) (a b : Rˣ) :
    ![0, c] ᵥ* ((dg2 a b : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = ![0, c * b] := by
  ext j
  fin_cases j <;> simp [dg2, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
