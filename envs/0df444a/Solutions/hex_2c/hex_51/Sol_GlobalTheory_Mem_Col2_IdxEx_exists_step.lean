-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IdxEx.exists_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:51:34.414547+00:00
-- url     : https://prove2.me/submissions/0c6ed88d-05d6-4b44-8de9-c824d95411be

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_52.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNormalFormLattice
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormCoordinates
import Definitions.hex_91.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedBoxSumAtPrimeEqOfBoundedSchwartz
import Definitions.hex_e6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingBoundedIntegral
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentRadicalsActAffineUnfoldingSpaces
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingAffineSpaceMemIffIntrinsic
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ParahoricLeIntegralGl
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_0a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleRepresentativesFiniteLevelCosetsStatement
import Definitions.hex_4d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormModuloUnipotentSemidirectStatement
import Definitions.hex_aa.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatticeNormalFormOfBetweenStatement
import Definitions.hex_51.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnLevelAtTwistPrimeStatement
import Definitions.hex_1e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrimeStatement
import Definitions.hex_46.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeOneAddPrimeSmulEqOneStatement
import Definitions.hex_85.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepDatumBoundedAtTypePrimeStatement
import Definitions.hex_ed.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineEigenvalueEqOneOfBoxSumNeZeroStatement
import Definitions.hex_a9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldingCharArgMulLeftUnipotentStatement
import Definitions.hex_d7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneDetEqOneStatement
import Definitions.hex_de.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupModTypePrimeStatement
import Definitions.hex_53.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelGroupReductionStepZeroTypePrimeStatement
import Definitions.hex_db.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterStepZeroTypePrimeStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelStepZeroAtTwistPrimeFullStatement
import Definitions.hex_15.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjConjLevelLeIntegralGLAtTypePrimeStatement
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormViaMatrixStatement
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Theorems.hex_b9.hex_b0.Thm_GlobalTheory_Mem_Col2_IdxEx_exists_reps
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps
import Theorems.hex_f4.hex_93.Thm_GlobalTheory_Proof_NormalFormAtPrime_sameDC_refl
import Theorems.hex_d0.hex_ec.Thm_GlobalTheory_Proof_NormalFormAtPrime_sameDC_trans
import Theorems.hex_eb.hex_03.Thm_GlobalTheory_Proof_lattice_normal_form_coordinates_latticeNormalFormCoord_of
import Theorems.hex_55.hex_07.Thm_GlobalTheory_QNormalShape_exists_shape
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_QNormal_between_of_nf
import Theorems.hex_7e.hex_ed.Thm_GlobalTheory_QNormal_first_unipotent_class_transfer
import Theorems.hex_63.hex_ed.Thm_GlobalTheory_QNormal_sameDC_mul
import Theorems.hex_ef.hex_d5.Thm_GlobalTheory_QNormal_sameDC_symm
import Theorems.hex_44.hex_8d.Thm_GlobalTheory_T_admissibleRepresentatives_finite_level_cosets
import Theorems.hex_ea.hex_17.Thm_GlobalTheory_T_hasLatticeNormalForm_of_between
import Theorems.hex_89.hex_20.Thm_GlobalTheory_T_latticeNormalForm_modulo_unipotentSemidirect
import Theorems.hex_b7.hex_94.Thm_GlobalTheory_T_lattice_normal_form_coordinates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IdxEx
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm (NF)
open GlobalTheory.Proof.NormalFormAtPrime
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {P : rowSG Pr sel mu}
namespace GlobalTheory.Mem.Col2.IdxEx
theorem _root_.solution (hc : cst.Ok) (hd : DegOneUnram P.1) (hD : P.1 ∉ Pr.vGs → 2 * (R.m - 1) + 1 ≤ cst.D P) {i : ℕ}
    (hi : i + 3 ≤ R.m) (hm : P.1 ∉ Pr.vGs → cst.muq (i + 1) P ≠ 0) (A : Set (AutY X R i)) (hA : ∀ a ∈ A, Rep Pr i P.1 a) :
    ∃ F : Set (AutY X R (i + 1)), F.Finite ∧ (∀ h ∈ F, Rep Pr (i + 1) P.1 h ∧ ∃ a ∈ A, FiniteSumNonzeroLargeDepth Ch sel mu cst i P a h) ∧
      (∀ h ∈ F, ∀ h' ∈ F, SameDC (Pr := Pr) cst.sharp (i + 1) P.1 h h' → h = h') ∧
      ∀ h, admitted Pr (i + 1) P.1 h → (∃ a ∈ A, FiniteSumNonzeroLargeDepth Ch sel mu cst i P a h) →
        ∃ h' ∈ F, SameDC (Pr := Pr) cst.sharp (i + 1) P.1 h' h := by
  obtain ⟨ι, _, f, hf⟩ := GlobalTheory.T.admissibleRepresentatives_finite_level_cosets X Pr R cst.sharp (i + 1) P.1
  obtain ⟨F, a1, a2, a3, a4⟩ := exists_reps
    ⟨SameDC (Pr := Pr) cst.sharp (i + 1) P.1, sameDC_refl _ _ _, sameDC_symm, sameDC_trans⟩
    {h | admitted Pr (i + 1) P.1 h ∧ ∃ a ∈ A, FiniteSumNonzeroLargeDepth Ch sel mu cst i P a h}
    (fun h => Rep Pr (i + 1) P.1 h ∧ ∃ a ∈ A, FiniteSumNonzeroLargeDepth Ch sel mu cst i P a h) f
    (fun h hh h' hh' e => ⟨1, one_mem _, _, hf h h' hh.1 hh'.1 e, by group⟩) (by
      rintro h ⟨hh, a, ha, hE⟩
      by_cases hP : P.1 ∈ Pr.vGs
      · exact ⟨h, sameDC_refl _ _ _ _, ⟨hh, fun e => (e hP).elim⟩, a, ha, hE⟩
      · obtain ⟨ρ, hρ, e, z, hz⟩ := GlobalTheory.QNormalShape.exists_shape
          (GlobalTheory.Proof.lattice_normal_form_coordinates.latticeNormalFormCoord_of GlobalTheory.T.latticeNormalForm_modulo_unipotentSemidirect) X.E P.1 hd _ _ h
        have hn := GlobalTheory.T.hasLatticeNormalForm_of_between X Pr R _ P.1 hP h ρ e z hρ (hh.2 hP) hz
        have := hD hP
        refine ⟨ρ * h, sameDC_symm (sameDC_mul _ _ _ hρ), ⟨⟨fun e => (hP e).elim, fun _ => between_of_nf hP hn⟩, fun _ => hn⟩,
          a, ha, ?_⟩
        exact first_unipotent_class_transfer hc (by omega) hP hd (hm hP) (by omega) (one_mem _) hρ (one_mul _).symm rfl ((hA a ha).1.2 hP)
          ((hA a ha).1.2 hP) (hh.2 hP) (between_of_nf hP hn) hE)
  exact ⟨F, a1, a2, a3, fun h h1 h2 => a4 h ⟨h1, h2⟩⟩
end GlobalTheory.Mem.Col2.IdxEx
