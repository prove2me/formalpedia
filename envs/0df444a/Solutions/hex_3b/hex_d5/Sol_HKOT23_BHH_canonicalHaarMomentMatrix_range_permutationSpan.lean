-- Prove2me | solution 1 for HKOT23.BHH.canonicalHaarMomentMatrix_range_permutationSpan
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:16:24.035959+00:00
-- url     : https://prove2.me/submissions/fd7c0c2b-9fd2-47d0-94de-8c6d718452b5

import Definitions.hex_5e.hex_af.Def_HKOT23Verified_HKOT23BHHGroundSpaceCommutant
import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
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
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_fe.hex_98.Thm_HKOT23_BHH_canonicalHaarMomentMatrix_fixed_iff_permutationSpan
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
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
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23





namespace BHH



theorem canonicalHaarMoment_idempotent (d k : ℕ) :
    averagedMoment d k (QAlgorithms.Schur.unitaryHaar d)*
      averagedMoment d k (QAlgorithms.Schur.unitaryHaar d)=
        averagedMoment d k (QAlgorithms.Schur.unitaryHaar d) := by
  letI : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar d) := canonicalHaar_probability d
  letI : Measure.IsMulLeftInvariant (QAlgorithms.Schur.unitaryHaar d) := canonicalHaar_leftInvariant d
  letI : CompleteSpace (EuclideanSpace ℂ (MomentIndex d k)) :=
    inferInstanceAs (CompleteSpace (PiLp 2 (fun _ : MomentIndex d k => ℂ)))
  letI : CompleteSpace (EuclideanSpace ℂ (MomentIndex d k) →L[ℂ] EuclideanSpace ℂ (MomentIndex d k)) :=
    ContinuousLinearMap.instCompleteSpace (σ := RingHom.id ℂ)
  exact haar_representation_idempotent (QAlgorithms.Schur.unitaryHaar d) (unitaryMomentHom d k)
    (unitaryMomentMap_integrable d k _)





theorem canonicalHaarMomentMatrix_idempotent (d k : ℕ) :
    canonicalHaarMomentMatrix d k*canonicalHaarMomentMatrix d k=canonicalHaarMomentMatrix d k := by
  let F := (Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ)).symm
  change F (averagedMoment d k (QAlgorithms.Schur.unitaryHaar d))*
    F (averagedMoment d k (QAlgorithms.Schur.unitaryHaar d))=_
  exact (F.map_mul' _ _).symm.trans (congrArg F (canonicalHaarMoment_idempotent d k))



end BHH
end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution (d k : ℕ) :
    LinearMap.range (HKOT23.BHH.canonicalHaarMomentMatrix d k).mulVecLin=HKOT23.BHH.permutationMomentSpan d k := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    apply (HKOT23.BHH.canonicalHaarMomentMatrix_fixed_iff_permutationSpan d k _).mp
    change (HKOT23.BHH.canonicalHaarMomentMatrix d k).mulVec ((HKOT23.BHH.canonicalHaarMomentMatrix d k).mulVec y)=_
    rw [Matrix.mulVec_mulVec,HKOT23.BHH.canonicalHaarMomentMatrix_idempotent]
    rfl
  · intro hx
    exact ⟨x,(HKOT23.BHH.canonicalHaarMomentMatrix_fixed_iff_permutationSpan d k x).mpr hx⟩
