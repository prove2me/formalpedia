-- Prove2me | Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
-- name    : HKOT23Verified_HKOT23PlacedHaarProjection
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:53:17.119173+00:00
-- url     : https://prove2.me/theorems/4266ff3e-770d-5ecf-9bfe-79831830d13e
-- statement:
--   For $b\ge2$, $k\in\mathbb N$, and an adjacent edge $e\in\operatorname{Fin}(b-1)$, let $\iota_e:U(4)\to U(2^b)$ be local placement and let $R_{2^b,k}$ be the paired $(k+1)$-copy moment representation. Define
--   $$P_e=\operatorname{Mat}\left(\int_{U(4)}R_{2^b,k}(\iota_e(U))\,dH_4(U)\right),\qquad H_{b,k}=\sum_{e=0}^{b-2}(I-P_e).$$
--   The matrices act on the paired moment index set of size $(2^b)^{2(k+1)}$; the Hamiltonian is the unnormalized edge sum.
--
--   The bundle includes proofs that every averaged operator and its matrix are self-adjoint and idempotent, and hence that $H_{b,k}$ is positive semidefinite. These are structural projection and positivity facts; a quantitative spectral gap is established separately.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23PlacedHaarProjection.lean, lines 11–89 (source module Solutions.HKOT23PlacedHaarProjection). BHH16, https://arxiv.org/pdf/1208.0692v4, actual open-chain moment Hamiltonian (28)–(29), Lemmas 16–17; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_40.hex_fc.Def_HKOT23Verified_HKOT23HaarMomentProjection
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_52.hex_37.Def_HKOT23Verified_HKOT23LocalEmbeddingHom
import Definitions.hex_43.hex_9a.Def_HKOT23Verified_HKOT23LocalStepLaw
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH

noncomputable def placedHaarMoment {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :=
  ∫ U : Matrix.unitaryGroup (Fin 4) ℂ,
    HKOT23.unitaryMomentMap (2^b) k (localEmbeddedUnitary hb edge U) ∂QAlgorithms.Schur.unitaryHaar 4

theorem placedHaarMoment_selfAdjoint {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :
    IsSelfAdjoint (placedHaarMoment hb edge k) := by
  let R := EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k) →L[ℂ]
    EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k)
  let f := fun U : Matrix.unitaryGroup (Fin 4) ℂ =>
    HKOT23.unitaryMomentMap (2^b) k (localEmbeddedUnitary hb edge U)
  letI : Measure.IsInvInvariant (QAlgorithms.Schur.unitaryHaar 4) := canonicalHaar_invInvariant 4
  have hstar (U : Matrix.unitaryGroup (Fin 4) ℂ) : f U⁻¹=star (f U) := by
    have he := map_inv (localEmbeddingHom hb edge) U
    change localEmbeddedUnitary hb edge U⁻¹=(localEmbeddedUnitary hb edge U)⁻¹ at he
    dsimp only [f]
    rw [he,HKOT23.unitaryMomentMap_inv]
  have hi := (starL ℝ : R ≃L[ℝ] R).integral_comp_comm
    (μ := QAlgorithms.Schur.unitaryHaar 4) f
  change (∫ U,star (f U) ∂QAlgorithms.Schur.unitaryHaar 4)=
    star (∫ U,f U ∂QAlgorithms.Schur.unitaryHaar 4) at hi
  change star (∫ U,f U ∂QAlgorithms.Schur.unitaryHaar 4)=(∫ U,f U ∂QAlgorithms.Schur.unitaryHaar 4)
  rw [← hi]
  simp_rw [← hstar]
  exact integral_inv_eq_self _ _

theorem placedHaarMoment_idempotent {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :
    placedHaarMoment hb edge k*placedHaarMoment hb edge k=placedHaarMoment hb edge k := by
  letI : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar 4) := canonicalHaar_probability 4
  letI : Measure.IsMulLeftInvariant (QAlgorithms.Schur.unitaryHaar 4) := canonicalHaar_leftInvariant 4
  letI : CompleteSpace (EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k)) :=
    inferInstanceAs (CompleteSpace (PiLp 2 (fun _ : HKOT23.MomentIndex (2^b) k => ℂ)))
  letI : CompleteSpace (EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k) →L[ℂ]
      EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k)) :=
    ContinuousLinearMap.instCompleteSpace (σ := RingHom.id ℂ)
  let T := (unitaryMomentHom (2^b) k).comp (localEmbeddingHom hb edge)
  have hi : Integrable T (QAlgorithms.Schur.unitaryHaar 4) :=
    ((HKOT23.unitaryMomentMap_continuous (2^b) k).comp
      (localEmbeddedUnitary_continuous hb edge)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  exact haar_representation_idempotent (QAlgorithms.Schur.unitaryHaar 4) T hi

noncomputable def placedHaarProjector {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :
    Matrix (HKOT23.MomentIndex (2^b) k) (HKOT23.MomentIndex (2^b) k) ℂ :=
  (Matrix.toEuclideanCLM (n := HKOT23.MomentIndex (2^b) k) (𝕜 := ℂ)).symm (placedHaarMoment hb edge k)

theorem placedHaarProjector_isHermitian {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :
    (placedHaarProjector hb edge k).IsHermitian := by
  let F := (Matrix.toEuclideanCLM (n := HKOT23.MomentIndex (2^b) k) (𝕜 := ℂ)).symm
  change star (F (placedHaarMoment hb edge k))=F (placedHaarMoment hb edge k)
  exact (F.map_star' _).symm.trans (congrArg F (placedHaarMoment_selfAdjoint hb edge k).star_eq)

theorem placedHaarProjector_idempotent {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :
    placedHaarProjector hb edge k*placedHaarProjector hb edge k=placedHaarProjector hb edge k := by
  let F := (Matrix.toEuclideanCLM (n := HKOT23.MomentIndex (2^b) k) (𝕜 := ℂ)).symm
  change F (placedHaarMoment hb edge k)*F (placedHaarMoment hb edge k)=F (placedHaarMoment hb edge k)
  exact (F.map_mul' _ _).symm.trans (congrArg F (placedHaarMoment_idempotent hb edge k))

/-- The actual open-chain moment Hamiltonian in BHH16 (28)--(29), in
the paired global tensor coordinates used by the HKOT23 formalization. -/
noncomputable def localMomentHamiltonian {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :=
  ∑ edge : Fin (b-1), (1-placedHaarProjector hb edge k)

/-- Each local term is the complementary orthogonal projection, so the
source Hamiltonian is positive. This is not a quantitative gap estimate. -/
theorem localMomentHamiltonian_posSemidef {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (localMomentHamiltonian hb k).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro edge _
  let P := placedHaarProjector hb edge k
  have hP : P.IsHermitian := placedHaarProjector_isHermitian hb edge k
  have hPP : P*P=P := placedHaarProjector_idempotent hb edge k
  have hS : (1-P).IsHermitian := Matrix.isHermitian_one.sub hP
  have hidem : (1-P)*(1-P)=1-P := by
    calc
      _ = 1-P-P+P*P := by noncomm_ring
      _ = _ := by rw [hPP]; abel
  have he : (1-P).conjTranspose*(1-P)=1-P := by rw [hS.eq,hidem]
  have hpos := Matrix.posSemidef_conjTranspose_mul_self (1-P)
  rwa [he] at hpos

end HKOT23.BHH

end


