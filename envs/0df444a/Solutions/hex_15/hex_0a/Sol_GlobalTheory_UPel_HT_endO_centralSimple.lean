-- Prove2me | solution 1 for GlobalTheory.UPel.HT.endO_centralSimple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T23:15:35.914811+00:00
-- url     : https://prove2.me/submissions/0bc240b3-99e3-46c4-94a1-c98d6ebc10dc

import Mathlib
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
import Theorems.hex_70.hex_09.Thm_GlobalTheory_UPel_HT_Datum_center_algO
import Theorems.hex_0c.hex_30.Thm_GlobalTheory_UPel_HT_Datum_finrank_algO
import Theorems.hex_93.hex_c5.Thm_GlobalTheory_UPel_HT_Datum_algO_simple
import Theorems.hex_dd.hex_0d.Thm_GlobalTheory_UPel_HT_Datum_centralizer_algO
import Theorems.hex_11.hex_f1.Thm_GroundTheory_Brauer_centralizer_centralizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.UPel.HT
theorem _root_.solution : ∀ {p : ℕ} [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p),
    Algebra.IsCentral D.F D.endO ∧ IsSimpleRing D.endO ∧ Module.finrank D.F D.endO = D.n ^ 2 := by
  intro p _ D
  haveI : IsSimpleRing D.algO := D.algO_simple
  haveI : IsSimpleRing (Module.End ℚ D.VQ) := GroundTheory.Brauer.isSimpleRing_end ℚ ℚ D.VQ
  have hs := GroundTheory.Brauer.isSimpleRing_centralizer D.algO
  have hdim := GroundTheory.Brauer.finrank_mul_finrank_centralizer D.algO
  have hcc := GroundTheory.Brauer.centralizer_centralizer D.algO
  rw [D.centralizer_algO] at hs hdim hcc
  haveI := D.freeLa; haveI := D.finLa
  have hV : Module.finrank ℚ D.VQ = D.m * D.n * Module.finrank ℚ D.F := by
    rw [Module.finrank_baseChange, D.rankLa]
  rw [Module.finrank_linearMap, hV, D.finrank_algO] at hdim
  have hd : 0 < Module.finrank ℚ D.F := Module.finrank_pos
  have hm := D.m_pos
  have hC : Module.finrank ℚ D.endO = D.n ^ 2 * Module.finrank ℚ D.F := by
    have h2 : D.m ^ 2 * Module.finrank ℚ D.F * Module.finrank ℚ D.endO =
        D.m ^ 2 * Module.finrank ℚ D.F * (D.n ^ 2 * Module.finrank ℚ D.F) := by rw [hdim]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h2
  have htow := Module.finrank_mul_finrank ℚ D.F D.endO
  refine ⟨⟨fun z hz => ?_⟩, hs, ?_⟩
  · have hz' : (z : Module.End ℚ D.VQ) ∈ D.algO := by
      rw [← hcc, Subalgebra.mem_centralizer_iff]
      intro y hy
      exact congrArg Subtype.val (Subalgebra.mem_center_iff.1 hz ⟨y, hy⟩)
    have hz2 : (z : Module.End ℚ D.VQ) ∈ Subalgebra.centralizer ℚ (D.algO : Set (Module.End ℚ D.VQ)) := by
      rw [D.centralizer_algO]; exact z.2
    obtain ⟨c, hc⟩ := D.center_algO z hz' fun h hh => (Subalgebra.mem_centralizer_iff ℚ).1 hz2 h hh
    exact ⟨c, Subtype.ext hc.symm⟩
  · rw [hC] at htow
    exact Nat.eq_of_mul_eq_mul_left hd (by rw [htow, mul_comm])
end GlobalTheory.UPel.HT
