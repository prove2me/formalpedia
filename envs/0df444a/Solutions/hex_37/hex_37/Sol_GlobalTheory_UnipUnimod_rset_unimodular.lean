-- Prove2me | solution 1 for GlobalTheory.UnipUnimod.rset_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:07:29.491839+00:00
-- url     : https://prove2.me/submissions/8e377193-f9b4-4205-a034-83c94b558569

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_13.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentUpperFacts
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Theorems.hex_2c.hex_3e.Thm_GlobalTheory_UnipUnimod_isUnimod_of_subset_Nset
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_UnipUnimod_isClosedSub_Rset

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
theorem _root_.solution : ∀ (k r : ℕ) (γ : Mat k r), γ ∈ GG k r → IsClosedSub k r (Rset k r γ) ∧
    ∀ μ, IsHaarOn (Rset k r γ) μ → IsUnimod (Rset k r γ) μ :=
  fun _ _ _ hγ => ⟨isClosedSub_Rset hγ, fun _ hμ =>
    isUnimod_of_subset_Nset (isClosedSub_Rset hγ) (fun _ h => h.1) hμ⟩
end GlobalTheory.UnipUnimod
