-- Prove2me | Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
-- name    : HKOT23Verified_HKOT23CanonicalHaar
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:42.761192+00:00
-- url     : https://prove2.me/theorems/b93c4bf0-2de0-5c40-8ca9-4d7081e24f7c
-- statement:
--   For every $d\in\mathbb N$, the canonical Haar measure $H_d$ on the compact group $U(d)$ is a probability measure and is invariant under left multiplication, right multiplication, and inversion. In particular,
--   $$H_d(U(d))=1,\qquad (U\mapsto UV)_*H_d=H_d\quad(V\in U(d)),\qquad (U\mapsto U^{-1})_*H_d=H_d.$$
--   The bundle includes the local second-countable-topology instance used for the measure arguments.
--
--   These proved measure properties supply the symmetry assumptions needed when averaging the moment representation; this bundle reuses the canonical Haar law rather than defining a new measure.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23CanonicalHaar.lean, lines 9–59 (source module Solutions.HKOT23CanonicalHaar). BHH16, https://arxiv.org/pdf/1208.0692v4, Haar moment operators in Definition 1 and (3); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
set_option backward.isDefEq.respectTransparency false
open MeasureTheory TopologicalSpace

namespace HKOT23.BHH

noncomputable local instance canonicalHaarSecondCountable (d : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin d) ℂ) := by
  letI : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

theorem canonicalHaar_probability (d : ℕ) :
    IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar d) := by
  constructor
  exact Measure.haarMeasure_self

theorem canonicalHaar_leftInvariant (d : ℕ) :
    Measure.IsMulLeftInvariant (QAlgorithms.Schur.unitaryHaar d) := by
  unfold QAlgorithms.Schur.unitaryHaar
  infer_instance

/-- The canonical probability Haar law on the compact unitary group is
right invariant as well as left invariant. -/
theorem canonicalHaar_map_mul_right (d : ℕ) (V : Matrix.unitaryGroup (Fin d) ℂ) :
    (QAlgorithms.Schur.unitaryHaar d).map (fun U => U*V)=QAlgorithms.Schur.unitaryHaar d := by
  let H := QAlgorithms.Schur.unitaryHaar d
  letI : IsProbabilityMeasure H := canonicalHaar_probability d
  letI : Measure.IsMulLeftInvariant H := canonicalHaar_leftInvariant d
  let K : PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ) :=
    ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have hmeas : Measurable (fun U : Matrix.unitaryGroup (Fin d) ℂ => U*V) := by fun_prop
  letI : IsProbabilityMeasure (H.map (fun U => U*V)) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have h1 := Measure.haarMeasure_unique H K
  have h2 := Measure.haarMeasure_unique (H.map (fun U => U*V)) K
  have hK : (K : Set (Matrix.unitaryGroup (Fin d) ℂ))=Set.univ := rfl
  rw [hK,measure_univ,one_smul] at h1 h2
  exact h2.trans h1.symm

/-- Inversion preserves normalized Haar on U(d). This symmetry supplies
the self-adjointness of Haar-averaged moment representations in BHH16. -/
theorem canonicalHaar_invInvariant (d : ℕ) :
    Measure.IsInvInvariant (QAlgorithms.Schur.unitaryHaar d) := by
  let H := QAlgorithms.Schur.unitaryHaar d
  letI : IsProbabilityMeasure H := canonicalHaar_probability d
  letI : Measure.IsMulLeftInvariant H := canonicalHaar_leftInvariant d
  letI : Measure.IsMulRightInvariant H := ⟨canonicalHaar_map_mul_right d⟩
  letI : IsProbabilityMeasure H.inv :=
    Measure.isProbabilityMeasure_map (show AEMeasurable Inv.inv H from continuous_inv.measurable.aemeasurable)
  let K : PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ) :=
    ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have h1 := Measure.haarMeasure_unique H K
  have h2 := Measure.haarMeasure_unique H.inv K
  have hK : (K : Set (Matrix.unitaryGroup (Fin d) ℂ))=Set.univ := rfl
  rw [hK,measure_univ,one_smul] at h1 h2
  exact ⟨h2.trans h1.symm⟩

end HKOT23.BHH

end


