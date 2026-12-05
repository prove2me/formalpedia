-- Prove2me | solution 1 for GlobalTheory.WinLift.Top.c_solve
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:55:27.322581+00:00
-- url     : https://prove2.me/submissions/f228fe1c-8457-4fa5-8092-50a64d720dbb

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_7e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePadicOfFrobeniusEigenAinf
import Definitions.hex_24.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusXiEqPMulUnitStatement
import Definitions.hex_28.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfFrameLiftTwistedFrobeniusStatement
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Definitions.hex_84.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoWindowsOfMatrixCongrModTauStatement
import Definitions.hex_6f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameInvariantEqZeroOfTauDvdStatement
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdFrobXiSub
import Definitions.hex_11.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMatrixLiftModTauAinfStatement
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentInvTransposeBlockFrobeniusAinfOfFrameStatement
import Definitions.hex_77.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNilpotentBlockFrobeniusXiAinfOfFrameBlockPStatement
import Definitions.hex_20.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfSolutionOfApproxModPhiXiMuStatement
import Definitions.hex_80.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdLiftOfFrameMatrixEquationStatement
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLiftSolvesModFrobXiMuStatement
import Definitions.hex_44.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeLiftSolvesModFrobXiMuStatement
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobXiEigenvectorEqOfFrameImageEqStatement
import Definitions.hex_4a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrameSolutionCongrEqTransposeMulStatement
import Definitions.hex_bc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrameSolutionMulCongrGmTransposeStatement
import Definitions.hex_88.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WindowLiftToFontaineAinfMatrices
import Theorems.hex_5c.hex_6b.Thm_GlobalTheory_T_ainf_frobenius_semilinear_equation_existsUnique
import Theorems.hex_ed.hex_a3.Thm_GlobalTheory_WTop_mulVec_add_mul
import Theorems.hex_6e.hex_57.Thm_GlobalTheory_WinLift_frob_mu
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory.WTop
set_option maxHeartbeats 1000000
theorem main : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ (ι : Type) [Fintype ι] (N : Matrix ι ι (Ainf p O)) (v0 : ι → Ainf p O), IsNil (WittVector.fontaineTheta O p) WittVector.frobenius N → (∀ i, WittVector.frobenius (xi ε) * Sandwich.mu ε ∣ N.mulVec (fun j => WittVector.frobenius (v0 j)) i - WittVector.frobenius (xi ε) * v0 i) → ∃ w : ι → Ainf p O, (∀ i, Sandwich.mu ε ∣ w i - v0 i) ∧ ∀ i, WittVector.frobenius (xi ε) * w i = N.mulVec (fun j => WittVector.frobenius (w j)) i := by
  intro p _ C _ _ _ v O _ _ _ _ _ hv ε hε ι _ N v0 hN h
  choose c hc using h
  obtain ⟨z, hz⟩ := (GlobalTheory.T.ainf_frobenius_semilinear_equation_existsUnique p C v O hv ε hε ι N hN).1 c
  refine ⟨fun i => v0 i + Sandwich.mu ε * z i, fun i => ⟨z i, by ring⟩, fun i => ?_⟩
  have hw : (fun j => WittVector.frobenius (v0 j + Sandwich.mu ε * z j)) =
      fun j => WittVector.frobenius (v0 j) +
        (WittVector.frobenius (xi ε) * Sandwich.mu ε) * WittVector.frobenius (z j) := by
    funext j
    rw [map_add, map_mul, GlobalTheory.WinLift.frob_mu]
  rw [hw, mulVec_add_mul]
  linear_combination (-1 : Ainf p O) * hc i + WittVector.frobenius (xi ε) * Sandwich.mu ε * hz i
end GlobalTheory.WTop
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_ainf_solution_of_approx_mod_phi_xi_mu : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ (ι : Type) [Fintype ι] (N : Matrix ι ι (Ainf p O)) (v0 : ι → Ainf p O), IsNil (WittVector.fontaineTheta O p) WittVector.frobenius N → (∀ i, WittVector.frobenius (xi ε) * Sandwich.mu ε ∣ N.mulVec (fun j => WittVector.frobenius (v0 j)) i - WittVector.frobenius (xi ε) * v0 i) → ∃ w : ι → Ainf p O, (∀ i, Sandwich.mu ε ∣ w i - v0 i) ∧ ∀ i, WittVector.frobenius (xi ε) * w i = N.mulVec (fun j => WittVector.frobenius (w j)) i := by
  first | exact @GlobalTheory.WTop.main | exact GlobalTheory.WTop.main | (intros; apply GlobalTheory.WTop.main <;> assumption)
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WinLift GlobalTheory.WinLift.Top
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ (ι : Type) [Fintype ι] (N : Matrix ι ι (Ainf p O)) (v0 : ι → Ainf p O), IsNil (WittVector.fontaineTheta O p) WittVector.frobenius N → (∀ i, WittVector.frobenius (xi ε) * Sandwich.mu ε ∣ N.mulVec (fun j => WittVector.frobenius (v0 j)) i - WittVector.frobenius (xi ε) * v0 i) → ∃ w : ι → Ainf p O, (∀ i, Sandwich.mu ε ∣ w i - v0 i) ∧ ∀ i, WittVector.frobenius (xi ε) * w i = N.mulVec (fun j => WittVector.frobenius (w j)) i := by
  exact GlobalTheory.T.exists_ainf_solution_of_approx_mod_phi_xi_mu
