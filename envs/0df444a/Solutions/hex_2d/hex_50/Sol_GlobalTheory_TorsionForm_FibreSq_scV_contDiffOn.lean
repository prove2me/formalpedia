-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FibreSq.scV_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:21:18.253132+00:00
-- url     : https://prove2.me/submissions/74d06add-1aa5-4a86-8198-f69d8cfc9ff0

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
import Theorems.hex_17.hex_33.Thm_GlobalTheory_TorsionForm_FibreSq_scV_vert
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_f1.hex_bb.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_hor_cd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.TorsionForm.FibreSq
theorem _root_.solution (hτ : IsPeriodMap B τ) (β : Fin n → E) (k : Idx n g) :
    ContDiffOn ℝ ∞ (scV τ β k) (cov B g) := by
  rcases k with ⟨i, d, r⟩ | k
  · cases r
    · exact SuperconnSmooth.hor_cd hτ (β i)
    · exact (contDiffOn_const (c := Complex.I)).smul (SuperconnSmooth.hor_cd hτ (β i))
  · obtain ⟨w, -, e⟩ := scV_vert τ β k
    rw [e]; exact contDiffOn_const
end GlobalTheory.TorsionForm.FibreSq
