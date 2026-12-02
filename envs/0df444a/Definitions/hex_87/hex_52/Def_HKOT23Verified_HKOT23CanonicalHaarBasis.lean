-- Prove2me | Definitions.hex_87.hex_52.Def_HKOT23Verified_HKOT23CanonicalHaarBasis
-- name    : HKOT23Verified_HKOT23CanonicalHaarBasis
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:50.010135+00:00
-- url     : https://prove2.me/theorems/87525a01-e679-5fa8-aca5-4ed4f7d2aaa1
-- statement:
--   For $d\in\mathbb N$, construct the source interface $\operatorname{HaarBasis}(d)$ using the canonical normalized Haar measure on $U(d)$. Its law is transported through the identity between the two libraries' Borel measurable-space presentations; probability and left invariance follow from the canonical Haar properties.
--
--   The bundle also proves that this identity transport commutes with pushforward by a self-map when both measurable-space structures are Borel. This supplies a concrete Haar-basis object with its required proofs, so its existence is available for later permutation-frame and pure-state moment arguments.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23CanonicalHaarBasis.lean, lines 11–42 (source module Solutions.HKOT23CanonicalHaarBasis). BHH16, https://arxiv.org/pdf/1208.0692v4, normalized Haar moments; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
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
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH

theorem transportBorelMeasure_map {α : Type*} [TopologicalSpace α]
    {m₁ m₂ : MeasurableSpace α} [@BorelSpace α _ m₁] [@BorelSpace α _ m₂]
    (μ : @Measure α m₁) (f : α → α) :
    @Measure.map α α m₂ m₂ f (HKOT23.transportBorelMeasure (m₁ := m₁) (m₂ := m₂) μ)=
      HKOT23.transportBorelMeasure (m₁ := m₁) (m₂ := m₂) (@Measure.map α α m₁ m₁ f μ) := by
  have hms : m₁=m₂ := (@BorelSpace.measurable_eq α _ m₁ _).trans
    (@BorelSpace.measurable_eq α _ m₂ _).symm
  subst m₂
  simp only [HKOT23.transportBorelMeasure,Measure.map_id]



/-- The concrete normalized Haar measure supplies the source paper's
Haar-basis interface; its existence is not an additional assumption. -/
noncomputable def canonicalHaarBasis (d : ℕ) : IncoherentPurity.Adaptive.HaarBasis d where
  law := HKOT23.transportBorelMeasure (QAlgorithms.Schur.unitaryHaar d)
  probability := by
    letI : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar d) := canonicalHaar_probability d
    exact HKOT23.transportBorelMeasure_probability _
  invariant := by
    letI : Measure.IsMulLeftInvariant (QAlgorithms.Schur.unitaryHaar d) := canonicalHaar_leftInvariant d
    intro U
    rw [transportBorelMeasure_map]
    exact congrArg (HKOT23.transportBorelMeasure) (MeasureTheory.map_mul_left_eq_self _ U)





end HKOT23.BHH

end


