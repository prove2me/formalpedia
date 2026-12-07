-- Prove2me | solution 2 for GlobalTheory.RowTransport.rho_single_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:36:45.567083+00:00
-- url     : https://prove2.me/submissions/cddc8ada-7390-4760-a8a0-47cfc73dd054

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinPt
import Definitions.hex_34.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplTupBijective
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_65.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalBasePtTopMinors
import Definitions.hex_1a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomRowTransportContragredient
import Theorems.hex_c8.hex_fb.Thm_GlobalTheory_RowTransport_rho_X
import Theorems.hex_86.hex_83.Thm_GlobalTheory_RowTransport_rowSub_X
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.RowTransport
open GlobalTheory.MinorFrame MvPolynomial
section Fock
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {D : D7} {a b : ℕ}
theorem der_sum_apply {R κ : Type} [CommRing R] [Algebra ℂ R] (s : Finset κ) (f : κ → Derivation ℂ R R) (x : R) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]
end Fock
end GlobalTheory.RowTransport
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RowTransport
open GlobalTheory.MinorFrame MvPolynomial
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {D : D7} {a b : ℕ}
theorem solution (τ : D.what₂.Tau) (Y : Matrix (Fin b) (Fin b) ℂ) (P : PolF D b a) :
    rho (Pi.single τ Y) P = ∑ i, ∑ l, Y i l • ∑ j, X (τ, i, j) * pderiv (τ, l, j) P := by
  have : (rho (Pi.single τ Y) : Derivation ℂ (PolF D b a) (PolF D b a)) =
      ∑ i, ∑ l, Y i l • ∑ j, (X (τ, i, j) : PolF D b a) • pderiv (τ, l, j) := by
    refine derivation_ext ?_
    rintro ⟨σ, m, k⟩
    rw [rho_X, rowSub_X]
    simp only [der_sum_apply, Derivation.smul_apply, pderiv_X, smul_eq_mul, Pi.single_apply,
      Prod.mk.injEq]
    by_cases h : σ = τ
    · subst h
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single m, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · simp [h]
  rw [this]
  simp only [der_sum_apply, Derivation.smul_apply, smul_eq_mul]
