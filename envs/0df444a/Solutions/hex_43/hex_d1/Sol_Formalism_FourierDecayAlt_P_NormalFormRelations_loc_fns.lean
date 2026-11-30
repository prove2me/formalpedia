-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.loc_fns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:07:46.394705+00:00
-- url     : https://prove2.me/submissions/d0e612f7-4250-46da-b77f-876d7f050313

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Theorems.hex_cb.hex_1b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_loc_fn
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}
variable {L : LevelData (MA.A P (MA.DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (hM : MA.IsModelLevel P (MA.DQ P) L) {f : MA.A P (MA.DQ P)} (hf : f ∈ Subring.closure L.fns) :
    f ∈ locAlg P := by
  refine (Subring.closure_le (t := (locAlg P).toSubring)).2 (fun f hf => ?_) hf
  obtain ⟨-, -, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, hg, hgi, -⟩ := hM
  simp only [LevelData.fns, Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with ((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | h)
  · rw [hc]; exact loc_fn _ _
  · rw [hci]; exact loc_fn _ _
  · rw [hcb]; exact loc_fn _ _
  · rw [hcbi]; exact loc_fn _ _
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hz]; exact loc_fn _ _
    · rw [hzi]; exact loc_fn _ _
    · rw [hzb]; exact loc_fn _ _
    · rw [hzbi]; exact loc_fn _ _
    · rw [hg]; exact loc_fn _ _
    · rw [hgi]; exact loc_fn _ _
end Formalism.FourierDecayAlt.P.NormalFormRelations
