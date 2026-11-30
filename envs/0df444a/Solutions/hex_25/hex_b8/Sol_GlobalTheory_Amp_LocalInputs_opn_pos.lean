-- Prove2me | solution 1 for GlobalTheory.Amp.LocalInputs.opn_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:30:03.39776+00:00
-- url     : https://prove2.me/submissions/4c216d08-30af-478f-b268-3dd4dcd693b5

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_6f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOneOfUniq
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OpnFrobCompare
import Definitions.hex_df.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocInOfUniqOfDecLow
import Theorems.hex_08.hex_2b.Thm_GlobalTheory_Amp_LocalInputs_hpk_det
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup
import Theorems.hex_f9.hex_66.Thm_GlobalTheory_SgInf_opn_mul_le
import Theorems.hex_85.hex_33.Thm_GlobalTheory_SgInf_opn_nonneg
import Theorems.hex_4f.hex_e1.Thm_GlobalTheory_SgInf_opn_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LocalInputs
namespace GlobalTheory.Amp.LocalInputs
theorem _root_.solution {k r : ℕ} {g : Mat k r} (hg : g ∈ GG k r) : 0 < opn g := by
  have hu := ((uHGroup _ _ (hpk_det k r)).2.2 g hg).1
  have h := opn_mul_le g⁻¹ g
  rw [nonsing_inv_mul _ hu, opn_one] at h
  rcases (opn_nonneg g).lt_or_eq with h0 | h0
  · exact h0
  · rw [← h0] at h; linarith
end GlobalTheory.Amp.LocalInputs
