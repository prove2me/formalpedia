-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionComplex_proof_1269349ee867
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:43:22.399714+00:00
-- url     : https://prove2.me/submissions/65e3b728-67c3-4c12-a27b-5a43a2f7e387

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_4c.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_mem_locPart_7d21f68544b9
import Theorems.hex_6c.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_exists_lift_locPart_28101b3b4c67
import Theorems.hex_50.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ker_locPart_bdba251537d3
import Theorems.hex_22.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_eq_zero_of_p_smul_08e134eb847e
import Theorems.hex_a7.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_p_smul_f33eee1ec6d3
import Theorems.hex_1e.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_mem_cechCc_iff_17269fb83ea9
import Theorems.hex_d0.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redCoch_cechD_45f26d5bbe96
import Theorems.hex_18.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redCoch_apply_4542976a6260


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open FibreReduction
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ReductionComplex
theorem _root_.solution : ReductionComplex.Statement := by
  intro K _ _ ι _ _ Ω _ y D p a hV hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, ⟨hprime, hhom, -⟩, hhor, -⟩ := hV
  refine ⟨fun n w => redCoch_cechD y p n w, fun n w hw => ?_, fun n z hz => ?_, fun n w hw h0 => ?_,
    fun n w h => ?_, fun n w => ?_⟩
  · exact mem_cechCc_iff.mpr fun I => redLoc_mem_locPart y p I.1 a (mem_cechCc_iff.mp hw I)
  · have hl : ∀ I : KH.Cell K ι n, ∃ x' ∈ KH.locPart ι (KH.quotPart ℤ (GenOnFibres.idealOver y ℤ)) (KH.cellMon ℤ I.1) a,
        redLoc y p I.1 x' = z I := fun I => exists_lift_locPart y p I.1 a (mem_cechCc_iff.mp hz I)
    choose w hw hwz using hl
    exact ⟨w, mem_cechCc_iff.mpr fun I => hw I, funext hwz⟩
  · have hl : ∀ I : KH.Cell K ι n, ∃ x' ∈ KH.locPart ι (KH.quotPart ℤ (GenOnFibres.idealOver y ℤ)) (KH.cellMon ℤ I.1) a,
        w I = (p : ℤ) • x' := fun I =>
      ker_locPart y p hhom I.1 a (mem_cechCc_iff.mp hw I) (by
        have h1 := congrFun h0 I
        rwa [redCoch_apply] at h1)
    choose w' hw' hww using hl
    exact ⟨w', mem_cechCc_iff.mpr fun I => hw' I, funext hww⟩
  · funext I
    exact eq_zero_of_p_smul y p hprime hhor hp.ne_zero I.1 (w I) (congrFun h I)
  · funext I
    rw [redCoch_apply]
    exact redLoc_p_smul y p I.1 (w I)
end ReductionComplex
end GroundTheory.Heights₂.Heights.HilbertSamuel
