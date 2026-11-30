-- Prove2me | solution 1 for GlobalTheory.Mem.VolUnique.exists_set_pos_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:52:19.057159+00:00
-- url     : https://prove2.me/submissions/9828f5cc-5cb3-454e-8313-08ce2d7d6379

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_1a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSetPosFinite
import Theorems.hex_9c.hex_51.Thm_GlobalTheory_UpqTopology_upq_lcsc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.VolUnique
namespace GlobalTheory.Mem.VolUnique
theorem _root_.solution (cd : CDHaar) (P Q : ℕ) :
    ∃ B : Set (UpqT P Q), MeasurableSet B ∧ cd.cd P Q B ≠ 0 ∧ cd.cd P Q B ≠ ⊤ := by
  obtain ⟨_, _, _, _, _, _⟩ := GlobalTheory.UpqTopology.upq_lcsc P Q
  haveI := cd.haar P Q
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : UpqT P Q)
  exact ⟨K, hK.measurableSet, (Measure.measure_pos_of_mem_nhds _ hK1).ne', hK.measure_lt_top.ne⟩
end GlobalTheory.Mem.VolUnique
