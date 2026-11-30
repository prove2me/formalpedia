-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.Asm.jc_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:16:46.37613+00:00
-- url     : https://prove2.me/submissions/cd1d632f-6a17-483d-bd27-2095c6f5a7f1

import Definitions.hex_05.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVan
import Definitions.hex_6e.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestSide
import Definitions.hex_6f.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_NilpotentPowers_IsNilpotentPowSub
import Theorems.hex_76.hex_49.Thm_PositivityTheory_RgUd_T_Desc_Asm_comm_aeval
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.Asm
theorem _root_.solution [CharZero k] {s w : Matrix (Fin n) (Fin n) k} (P : k[X])
    (hs : Module.End.IsSemisimple (Matrix.toLin' s)) (hc : Commute w s) (hn : IsNilpotent (w - s))
    (hPs : Module.End.IsSemisimple (Matrix.toLin' (aeval w P))) (hPn : IsNilpotent (w - aeval w P)) :
    aeval w P = s := by
  have hsP : Commute s (aeval w P) := comm_aeval hc.symm.eq P
  have hwP : Commute w (aeval w P) := comm_aeval rfl P
  have hcomm : Commute (w - aeval w P) (w - s) :=
    ((Commute.refl w).sub_left hwP.symm).sub_right (hc.sub_left hsP.symm)
  have hD : IsNilpotent (s - aeval w P) := by
    have e : (w - aeval w P) - (w - s) = s - aeval w P := by abel
    rw [← e]
    exact Commute.isNilpotent_sub hcomm hPn hn
  have e1 : ∀ M : Matrix (Fin n) (Fin n) k, Matrix.toLinAlgEquiv' M = Matrix.toLin' M := fun _ => rfl
  have hcl : Commute (Matrix.toLin' s) (Matrix.toLin' (aeval w P)) := by
    rw [← e1, ← e1]; exact hsP.map _
  have hss : Module.End.IsSemisimple (Matrix.toLin' (s - aeval w P)) := by
    rw [map_sub]; exact Module.End.IsSemisimple.sub_of_commute hcl hs hPs
  have hnl : IsNilpotent (Matrix.toLin' (s - aeval w P)) := by
    rw [← e1]; exact hD.map _
  have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hnl hss
  rw [LinearEquiv.map_eq_zero_iff, sub_eq_zero] at h0
  exact h0.symm
end PositivityTheory.RgUd.T.Desc.Asm
