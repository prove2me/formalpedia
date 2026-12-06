-- Prove2me | solution 1 for P2M_GlobalTheory_LeviCut_ExCut__a888ddad4ffb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:44:51.775862+00:00
-- url     : https://prove2.me/submissions/98375845-533f-4d4d-9e05-f1ff367ec6e4

import Mathlib
import Definitions.hex_77.hex_87.Def_Formalism_PieriBlockIdeals_StatementE
import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_37.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneProjectorWeightZeroInvarianceStatement
import Definitions.hex_20.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoConsecutiveProjectorInvarianceStatement
import Definitions.hex_cd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwoStatement
import Definitions.hex_d1.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointActionEndomorphismWeightBoundStatement
import Definitions.hex_b5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorValueHighestWeightVectorStatement
import Definitions.hex_a3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalarStatement
import Definitions.hex_61.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridDenominatorBoundStatement
import Definitions.hex_f3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaIntegralDenominatorBoundStatement
import Definitions.hex_e4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylModuleStructureGlProofStatement
import Definitions.hex_a1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylWeightSpreadBoundProofStatement
import Definitions.hex_ec.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSchurEndomorphismStatement
import Definitions.hex_6a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLatticeSubstIncreasingMapStableStatement
import Definitions.hex_cc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionStStatement
import Definitions.hex_66.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylHighestWeightRestrictionBlockDiagonalStatement
import Definitions.hex_53.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionRowOperatorsStatement
import Definitions.hex_3f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypothesesStatement
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLatticeExactExponentBlockCut
import Theorems.hex_32.hex_78.Thm_Formalism_CohomologicalDescent_LA_exact_z_specialization
import Theorems.hex_7f.hex_03.Thm_GlobalTheory_LeviCut_cut_incl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LA
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
theorem solution (hG : GridInv) (hA : AdjBdd) (hS : GridScalar) (hI : GridInt) (hN : NablaGl) (hB : NablaBdd)
    (hSch : NablaSchur) (hL : LeviProj) (hD : BetaDen) : Formalism.CohomologicalDescent.E.ExCut := by
  intro N lam hlam l hl lo w hU a ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hcast : ∀ c, c = b → exZ c c le_rfl (LD.res c (fun i => lam (a + i))) l =
      exZ b b le_rfl (LD.res b (fun i => lam (a + i))) l := by rintro c rfl; rfl
  rw [hcast (a + b - a) (by omega), Nat.add_sub_cancel_left]
  have hA1 : Antitone (LD.res a lam) := fun i j hij =>
    hlam (show (Fin.castAdd b i) ≤ Fin.castAdd b j from hij)
  have hA2 : Antitone (LD.res b (fun i => lam (a + i))) := fun i j hij =>
    hlam (show (Fin.natAdd a i) ≤ Fin.natAdd a j by rw [Fin.le_def] at hij ⊢; simpa using hij)
  obtain ⟨m₁, hm₁, h₁⟩ := exact_z_specialization a a le_rfl _ hA1 l hl
  obtain ⟨m₂, hm₂, h₂⟩ := exact_z_specialization b b le_rfl _ hA2 l hl
  obtain ⟨m, hm, hden⟩ := hD l w hl
  have hsp : ∀ i j : Fin (a + b), i ≤ j → lam i + j ≤ lam j + w + i := fun i j _ => by
    have h1 := (hU i i.2).2
    have h2 := (hU j j.2).1
    simp only [UnitNormBounds.UN] at h1 h2
    omega
  have hK : ∀ i j : Fin (a + b), LD.res (a + b) lam i ≤ LD.res (a + b) lam j + (w + 1 - (a + b)) := fun i j => by
    have hpos : 0 < a + b := lt_of_le_of_lt (Nat.zero_le _) i.2
    have h1 := hsp ⟨0, hpos⟩ ⟨a + b - 1, by omega⟩ (by simp [Fin.le_def])
    have h2 := hlam (show (⟨0, hpos⟩ : Fin (a + b)) ≤ i by simp [Fin.le_def])
    have h3 := hlam (show j ≤ (⟨a + b - 1, by omega⟩ : Fin (a + b)) by rw [Fin.le_def]; have := j.2; simp only; omega)
    simp only [LD.res] at h1 h2 h3 ⊢
    omega
  have hw' : (w + 1 - (a + b)) + (a + b) ≤ w + 1 := by
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · omega
    · have h1 := hsp ⟨0, hpos⟩ ⟨a + b - 1, by omega⟩ (by simp [Fin.le_def])
      have h2 := hlam (show (⟨0, hpos⟩ : Fin (a + b)) ≤ ⟨a + b - 1, by omega⟩ by simp [Fin.le_def])
      simp only [LD.res] at h1 h2
      omega
  have key := cut_incl hG hA hS hI hN hB hSch hL a b (LD.res (a + b) lam) hlam _ _ _ w _ h₁ h₂ hK hw' hden
  refine Nat.sInf_le ⟨m₁ * m₂ * m ^ (a * b), ?_, fun x hx => ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul hl).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hl).1 h with h | h
      · exact hm₁ h
      · exact hm₂ h
    · exact hm (hl.dvd_of_dvd_pow h)
  · convert key x hx using 3
    rw [pow_add, pow_add, mul_pow, ← pow_mul, mul_comm (Nat.log l w)]
    ring
