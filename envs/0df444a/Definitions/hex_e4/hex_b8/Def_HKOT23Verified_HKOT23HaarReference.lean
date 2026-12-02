-- Prove2me | Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
-- name    : HKOT23Verified_HKOT23HaarReference
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:40.74076+00:00
-- url     : https://prove2.me/theorems/e4b863a5-48d2-578a-a9f9-715f3027fb10
-- statement:
--   Let $\alpha$ be a topological space with two measurable-space structures, each equal to its Borel structure. For a measure $\mu$ in the first presentation, define its transport to the second by
--   $$\operatorname{transportBorelMeasure}(\mu)=\operatorname{id}_*\mu.$$
--   The bundle proves that a probability measure remains a probability measure under this transport. For a source Haar-basis object $H$ in dimension $d$, define its reference law on the matrix-unitary presentation $U(d)$ by transporting $H.\mathrm{law}$ in this way.
--
--   This reconciles measurable-space presentations on the same underlying unitary group without changing the underlying points or measurable events.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23HaarReference.lean, lines 10–28 (source module Solutions.HKOT23HaarReference). HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2, source Haar-law interface for the moment argument; BHH16, https://arxiv.org/pdf/1208.0692v4, Haar moments.

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23

/-- Transport between the two libraries' Borel measurable-space presentations.
The underlying point and every measurable event are unchanged. -/
noncomputable def transportBorelMeasure {α : Type*} [TopologicalSpace α]
    {m₁ m₂ : MeasurableSpace α} [@BorelSpace α _ m₁] [@BorelSpace α _ m₂]
    (μ : @Measure α m₁) : @Measure α m₂ :=
  @Measure.map α α m₁ m₂ id μ

theorem transportBorelMeasure_probability {α : Type*} [TopologicalSpace α]
    {m₁ m₂ : MeasurableSpace α} [@BorelSpace α _ m₁] [@BorelSpace α _ m₂]
    (μ : @Measure α m₁) [@IsProbabilityMeasure α m₁ μ] :
    @IsProbabilityMeasure α m₂ (transportBorelMeasure (m₁ := m₁) (m₂ := m₂) μ) := by
  have hms : m₁=m₂ := (@BorelSpace.measurable_eq α _ m₁ _).trans
    (@BorelSpace.measurable_eq α _ m₂ _).symm
  subst m₂
  simpa only [transportBorelMeasure,Measure.map_id] using
    (inferInstance : @IsProbabilityMeasure α m₁ μ)

noncomputable def haarReferenceLaw {d : ℕ} (H : IncoherentPurity.Adaptive.HaarBasis d) :
    Measure (Matrix.unitaryGroup (Fin d) ℂ) := transportBorelMeasure H.law



end HKOT23

end


