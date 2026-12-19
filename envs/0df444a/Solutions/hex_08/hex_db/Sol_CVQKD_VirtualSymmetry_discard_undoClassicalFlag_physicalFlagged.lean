-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.discard_undoClassicalFlag_physicalFlagged
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:42.492284+00:00
-- url     : https://prove2.me/submissions/282eeaca-a54b-42e0-bc73-3d6279131170

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_8a.hex_51.Def_CVQKD_Purification_PhysicalFlag
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_77.hex_33.Def_CVQKD_Purification_PhysicalFlagProperties_GaussExt
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_68.hex_3e.Thm_CVQKD_Heterodyne_rawDensity_covariance
import Theorems.hex_c5.hex_b6.Thm_CVQKD_VirtualSymmetry_eveBra_outputIsometry

noncomputable section

section
/-! The actual physical flagged attack has exactly the rotated-record
classical density field. All Eve operators and both honest records survive. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator ContinuousLinearMap
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Attaching a definite flag before actual optical measurement attaches the
same flag to the retained Eve density afterward. -/
private theorem rawDensity_fullTag (n : ℕ) {J : Type*} [Fintype J] (j : J)
    (ρ : HermitianTC (EveSpace (Occupation (ABModes n)) E))
    (z : Outcome n × Outcome n) :
    rawDensity n (sandwichMap
      (eveOutputIsometry (flagInsertIsometry j)).toContinuousLinearMap ρ) z =
      sandwichMap (TraceClass.insert j) (rawDensity n ρ z) := by
  simp only [rawDensity, map_smul, sandwichMap_comp, eveBra_outputIsometry]
  rfl

/-- A literal Hermitian representative of the full physical ensemble. -/
private theorem physicalFlagged_hermitian_sum (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) :
    ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs) =
      ∑ j : Flag n K, (fixedEnsemble n K).weight j •
        sandwichMap (eveOutputIsometry (flagInsertIsometry j)).toContinuousLinearMap
          (sandwichMap
            (eveABAction n ((fixedEnsemble n K).unitary j)).toLinearIsometry.toContinuousLinearMap
            (ofPositive ρ hρ)) := by
  apply operator_injective
  change (physicalFlagged n K ρ).val = _
  simp only [physicalFlagged, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    sandwichMap_operator]
  rfl

/-- The full measured physical flag is the exact diagonal assembly of the
original accepted field at inverse-rotated honest records. -/
private theorem acceptedDensity_physicalFlagged (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val)
    (A : Set (Outcome n × Outcome n))
    (hA : ∀ (j : Flag n K) z, z ∈ A ↔
      (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A)
    (z : Outcome n × Outcome n) :
    acceptedDensity n A
      (ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs)) z =
      diagonalAssembly (fun j : Flag n K => (fixedEnsemble n K).weight j •
        acceptedDensity n A (ofPositive ρ hρ)
          ((recordAction n ((fixedEnsemble n K).unitary j)).symm z)) := by
  rw [physicalFlagged_hermitian_sum n K ρ hρ hs]
  by_cases hz : z ∈ A
  · simp only [acceptedDensity, Set.indicator_of_mem hz]
    change rawDensityCLM n z (∑ j : Flag n K, (fixedEnsemble n K).weight j • _) = _
    rw [map_sum]
    simp only [map_smul, rawDensityCLM_apply, rawDensity_fullTag, rawDensity_covariance,
      diagonalAssembly]
    apply Finset.sum_congr rfl
    intro j _
    rw [Set.indicator_of_mem ((hA j z).mp hz)]
  · simp only [acceptedDensity, Set.indicator_of_notMem hz, diagonalAssembly]
    symm
    apply Finset.sum_eq_zero
    intro j _
    simp only [Set.indicator_of_notMem (mt (hA j z).mpr hz), smul_zero, map_zero]

/-- The literal controlled record change on the measured physical flag
recovers the original accepted field with an independent ensemble flag. -/
private theorem undoClassicalFlag_physicalFlagged (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val)
    (A : Set (Outcome n × Outcome n))
    (hA : ∀ (j : Flag n K) z, z ∈ A ↔
      (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A)
    (z : Outcome n × Outcome n) :
    undoClassicalFlag n (fixedEnsemble n K).unitary
      (acceptedDensity n A
        (ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs))) z =
      diagonalAssembly (fun j : Flag n K => (fixedEnsemble n K).weight j •
        acceptedDensity n A (ofPositive ρ hρ) z) := by
  change diagonalAssembly (fun j => diagonalBlock j (acceptedDensity n A
    (ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs))
      (recordAction n ((fixedEnsemble n K).unitary j) z))) = _
  congr 1
  funext j
  rw [acceptedDensity_physicalFlagged n K ρ hρ hs A hA,
    diagonalBlock_diagonalAssembly, MeasurableEquiv.symm_apply_apply]
end CVQKD.VirtualSymmetry
end

/-! The actual physical flagged attack has exactly the rotated-record
classical density field. All Eve operators and both honest records survive. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator ContinuousLinearMap
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem solution (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val)
    (A : Set (Outcome n × Outcome n))
    (hA : ∀ (j : Flag n K) z, z ∈ A ↔
      (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A)
    (z : Outcome n × Outcome n) :
    discardFlag (undoClassicalFlag n (fixedEnsemble n K).unitary
      (acceptedDensity n A
        (ofPositive (physicalFlagged n K ρ) (physicalFlagged_positive n K ρ hρ hs))) z) =
      acceptedDensity n A (ofPositive ρ hρ) z := by
  rw [undoClassicalFlag_physicalFlagged n K ρ hρ hs A hA, discardFlag_diagonalAssembly,
    ← Finset.sum_smul, (fixedEnsemble n K).weight_sum, one_smul]
