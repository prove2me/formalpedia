-- Prove2me | solution 1 for GlobalTheory.UnipUnimod.finite_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:19:11.317475+00:00
-- url     : https://prove2.me/submissions/4ce028dc-54b7-41b8-8e3a-43fb973b5d24

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_13.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentUpperFacts
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Theorems.hex_47.hex_1f.Thm_GlobalTheory_BesselPeriodCompare_isHaarOn_iff
import Theorems.hex_93.hex_8e.Thm_GlobalTheory_SgInf_IsClosedSub_isClosedSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.SnMass Metric
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.UnipUnimod
variable {k r : ℕ}
namespace GlobalTheory.UnipUnimod
theorem _root_.solution {S : Set (Mat k r)} (hS : IsClosedSub k r S) {μ : Measure (Mt k r)} (hμ : IsHaarOn S μ)
    {K : Set (Mt k r)} (hK : IsCompact K) : μ K < ⊤ := by
  have h := (GlobalTheory.BesselPeriodCompare.isHaarOn_iff hS.isClosedSubgroup μ).1 hμ
  have hle : μ K ≤ μ (K ∩ {x | Matrix.of x ∈ S}) := by
    refine measure_mono_ae ?_
    have hae : ∀ᵐ x ∂μ, Matrix.of x ∈ S := by rw [ae_iff]; exact hμ.2.2.1
    filter_upwards [hae] with x hx hK using ⟨hK, hx⟩
  exact lt_of_le_of_lt hle (h.2.2.1 _ (hK.inter_right hS.2.1) fun x hx => hx.2)
end GlobalTheory.UnipUnimod
