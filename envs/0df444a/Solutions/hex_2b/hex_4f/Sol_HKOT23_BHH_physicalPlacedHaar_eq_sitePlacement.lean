-- Prove2me | solution 1 for HKOT23.BHH.physicalPlacedHaar_eq_sitePlacement
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:34.275719+00:00
-- url     : https://prove2.me/submissions/ec32ce6b-0a4d-4f7c-b0ea-72e6612564fa

import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_43.hex_9a.Def_HKOT23Verified_HKOT23LocalStepLaw
import Definitions.hex_dd.hex_7c.Def_HKOT23Verified_HKOT23PhysicalMomentCoordinates
import Definitions.hex_6c.hex_4c.Def_HKOT23Verified_HKOT23PhysicalMomentPlacement
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_9d.hex_d5.Thm_HKOT23_BHH_canonicalHaarMomentMatrix_eq_integral
import Theorems.hex_81.hex_5b.Thm_HKOT23_BHH_localEmbeddedMoment_physical_matrix
import Theorems.hex_72.hex_06.Thm_HKOT23_BHH_placedHaarProjector_eq_integral
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH



theorem matrixCoordinatesCLM_apply {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) :
    matrixCoordinatesCLM I ((Matrix.toEuclideanCLM (𝕜 := ℂ)) A)=A :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm_apply_apply A



















end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory QAlgorithms QuantumLTF.Membership

namespace HKOT23.BHH





theorem placedMoment_integrable {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :
    Integrable (fun U : Matrix.unitaryGroup (Fin 4) ℂ =>
      HKOT23.unitaryMomentMap (2^b) k (localEmbeddedUnitary hb edge U))
      (QAlgorithms.Schur.unitaryHaar 4) := by
  letI : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar 4) := canonicalHaar_probability 4
  exact ((HKOT23.unitaryMomentMap_continuous (2^b) k).comp
    (localEmbeddedUnitary_continuous hb edge)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)







end HKOT23.BHH

end
section
set_option autoImplicit false

namespace HKOT23















theorem unitaryMomentMap_integrable (d k : ℕ)
    (μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [MeasureTheory.IsFiniteMeasure μ] : MeasureTheory.Integrable (unitaryMomentMap d k) μ :=
  (unitaryMomentMap_continuous d k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)



end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :
    HKOT23.BHH.reindexMatrixCLM (HKOT23.BHH.physicalMomentChainEquiv k b) (HKOT23.BHH.placedHaarProjector hb edge k)=
      HKOT23.BHH.sitePlacementCLM (HKOT23.BHH.adjacentWires hb edge)
        (HKOT23.BHH.reindexMatrixCLM (HKOT23.BHH.physicalMomentChainEquiv k 2) (HKOT23.BHH.canonicalHaarMomentMatrix 4 k)) := by
  letI : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar 4) := HKOT23.BHH.canonicalHaar_probability 4
  let Lb := HKOT23.BHH.matrixCoordinatesCLM (HKOT23.MomentIndex (2^b) k)
  let L4 := HKOT23.BHH.matrixCoordinatesCLM (HKOT23.MomentIndex 4 k)
  have hib : Integrable (fun U : Matrix.unitaryGroup (Fin 4) ℂ =>
      HKOT23.tpeMomentMatrix (k := k) (HKOT23.BHH.localEmbeddedUnitary hb edge U).val)
      (QAlgorithms.Schur.unitaryHaar 4) := by
    simpa only [Lb,HKOT23.unitaryMomentMap,HKOT23.BHH.matrixCoordinatesCLM_apply] using
      Lb.integrable_comp (HKOT23.BHH.placedMoment_integrable hb edge k)
  have hi4 : Integrable (fun U : Matrix.unitaryGroup (Fin 4) ℂ =>
      HKOT23.tpeMomentMatrix (k := k) U.val) (QAlgorithms.Schur.unitaryHaar 4) := by
    simpa only [L4,HKOT23.unitaryMomentMap,HKOT23.BHH.matrixCoordinatesCLM_apply] using
      L4.integrable_comp (HKOT23.unitaryMomentMap_integrable 4 k (QAlgorithms.Schur.unitaryHaar 4))
  let Rb := HKOT23.BHH.reindexMatrixCLM (HKOT23.BHH.physicalMomentChainEquiv k b)
  let R4 := HKOT23.BHH.reindexMatrixCLM (HKOT23.BHH.physicalMomentChainEquiv k 2)
  let S := HKOT23.BHH.sitePlacementCLM (I := ((Fin (k+1) → Fin 2) × (Fin (k+1) → Fin 2)))
    (HKOT23.BHH.adjacentWires hb edge)
  rw [HKOT23.BHH.placedHaarProjector_eq_integral,HKOT23.BHH.canonicalHaarMomentMatrix_eq_integral]
  calc
    _ = ∫ U : Matrix.unitaryGroup (Fin 4) ℂ,
        Rb (HKOT23.tpeMomentMatrix (k := k) (HKOT23.BHH.localEmbeddedUnitary hb edge U).val)
          ∂QAlgorithms.Schur.unitaryHaar 4 := (Rb.integral_comp_comm hib).symm
    _ = ∫ U : Matrix.unitaryGroup (Fin 4) ℂ,
        S (R4 (HKOT23.tpeMomentMatrix (k := k) U.val)) ∂QAlgorithms.Schur.unitaryHaar 4 :=
      integral_congr_ae (Filter.Eventually.of_forall
        (fun U => HKOT23.BHH.localEmbeddedMoment_physical_matrix hb edge k U))
    _ = _ := (S.comp R4).integral_comp_comm hi4
