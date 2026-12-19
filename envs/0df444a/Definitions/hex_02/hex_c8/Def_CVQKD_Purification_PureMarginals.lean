-- Prove2me | Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
-- name    : CVQKD_Purification_PureMarginals
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:28:24.552134+00:00
-- url     : https://prove2.me/theorems/02c8dcfb-a22a-5309-a80a-2a3db689e711
-- title:
--   CVQKD definitions for Purification / PureMarginals
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.PureMarginals` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Full countable pure-state marginals and their exact optical resolution. All occupation indices are retained. The marginal is constructed by the existing positive density integral in ambient bounded operators. Specifically, it provides `eveBra_occupationKet`, `opticalPureColumns_integrable`, `opticalPureColumns_integrable_volume`, `pureColumns_integrable`, `pureEveMarginal`, `pureHonestMarginal`, `pureTensorSwap`, `pureTensorSwap_apply` (8 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.PureMarginals` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/PureMarginals.lean#L21-L195

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase

/-! Full countable pure-state marginals and their exact optical resolution.
All occupation indices are retained. The marginal is constructed by the
existing positive density integral in ambient bounded operators. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

namespace LocalInst_CVQKD_Purification_PureMarginals
scoped instance occupationMeasurableSpace : MeasurableSpace (Occupation M) := ⊤
end LocalInst_CVQKD_Purification_PureMarginals
open scoped LocalInst_CVQKD_Purification_PureMarginals

omit [DecidableEq M] [SeparableSpace E] in
theorem pureColumns_integrable (ψ : EveSpace (Occupation M) E) :
    Integrable (fun d => rankOneHermitian (ψ d)) Measure.count := by
  apply integrable_count_iff.mpr
  simpa only [rankOneHermitian_norm] using
    (show Summable (fun d => ‖ψ d‖ ^ 2) by
      simpa using (lp.memℓp ψ).summable (by norm_num))

/-- The entire Eve marginal of the original completed pure vector. -/
def pureEveMarginal (ψ : EveSpace (Occupation M) E) : HermitianTC E :=
  densityIntegral (fun d => rankOneHermitian (ψ d)) Measure.count

theorem opticalPureColumns_integrable (ψ : EveSpace (Occupation M) E) :
    Integrable (fun α => rankOneHermitian (eveBra (opticalCoherent α) ψ)) (opticalMeasure M) := by
  apply (integrable_opticalBra_norm_sq ψ).mono'
  · exact (continuous_rankOneHermitian.comp (continuous_opticalBra_apply ψ)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => (rankOneHermitian_norm _).le

theorem opticalPureColumns_integrable_volume (ψ : EveSpace (Occupation M) E) :
    Integrable (fun α : Amplitudes M => rankOneHermitian (eveBra (opticalCoherent α) ψ)) volume := by
  apply (integrable_opticalBra_norm_sq_volume ψ).mono'
  · exact (continuous_rankOneHermitian.comp (continuous_opticalBra_apply ψ)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => (rankOneHermitian_norm _).le

omit [Fintype M] [SeparableSpace E] in
theorem eveBra_occupationKet (ψ : EveSpace (Occupation M) E) (d : Occupation M) :
    eveBra (occupationKet d) ψ = ψ d := by
  apply ext_inner_left ℂ
  intro e
  rw [inner_eveBra, occupationKet_inner_vector, eveCoordinate_apply]

section Swap
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Transpose the two complete countable occupation registers. -/
def pureTensorSwap : EveSpace (Occupation M) (Space N) ≃ₗᵢ[ℂ]
    EveSpace (Occupation N) (Space M) :=
  (eveBasis (occupationBasis (ι := Occupation N))).repr.trans
    ((occupationReindex (Equiv.prodComm (Occupation N) (Occupation M))).trans
      (eveBasis (occupationBasis (ι := Occupation M))).repr.symm)

omit [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] in
@[simp] theorem pureTensorSwap_apply (ψ : EveSpace (Occupation M) (Space N))
    (d : Occupation M) (e : Occupation N) : pureTensorSwap ψ e d = ψ d e := by
  have h := congrArg (fun w : lp (fun _ : Occupation N × Occupation M => ℂ) 2 => w (e,d))
    ((eveBasis (occupationBasis (ι := Occupation M))).repr.apply_symm_apply
      (occupationReindex (Equiv.prodComm (Occupation N) (Occupation M))
        ((eveBasis (occupationBasis (ι := Occupation N))).repr ψ)))
  simp only [eveBasis_repr, occupationReindex_apply, Equiv.prodComm_apply, Prod.swap_prod_mk] at h
  change inner ℂ (occupationBasis (ι := Occupation M) d) (pureTensorSwap ψ e) =
    inner ℂ (occupationBasis (ι := Occupation N) e) (ψ d) at h
  have hleft : inner ℂ (occupationBasis (ι := Occupation M) d) (pureTensorSwap ψ e) =
      pureTensorSwap ψ e d := (occupationBasis (ι := Occupation M)).repr_apply_apply _ _ |>.symm
  have hright : inner ℂ (occupationBasis (ι := Occupation N) e) (ψ d) = ψ d e :=
    (occupationBasis (ι := Occupation N)).repr_apply_apply _ _ |>.symm
  exact hleft.symm.trans (h.trans hright)

/-- The other actual marginal, with no finite-dimensional honest block. -/
def pureHonestMarginal (ψ : EveSpace (Occupation M) (Space N)) : HermitianTC (Space M) :=
  pureEveMarginal (pureTensorSwap ψ)

end Swap
end CVQKD.Purification


