-- Prove2me | solution 1 for GlobalTheory.SgInf.FolnerSets.isUnit_det_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:59:15.555875+00:00
-- url     : https://prove2.me/submissions/dbeeb888-64ec-4e18-808a-e54e85f2a83f

import Mathlib
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_a7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootDilationNormalizesContractsUnipotentStatement
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_66.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselUnitaryHaarUniqueStatement
import Definitions.hex_ab.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsFolnerSequenceBessel
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.FolnerSets
variable {k r : ℕ}
namespace GlobalTheory.SgInf.FolnerSets
theorem _root_.solution {g : Mat k r} (hg : g ∈ GG k r) : IsUnit g.det := by
  have hH : Hpk k r * Hpk k r = 1 := (hpkFacts k r).2.1
  have h : gᴴ * Hpk k r * g = Hpk k r := hg
  have : (Hpk k r * gᴴ * Hpk k r) * g = 1 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc gᴴ, h, hH]
  exact Matrix.isUnit_det_of_left_inverse this
end GlobalTheory.SgInf.FolnerSets
