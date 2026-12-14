-- Prove2me | solution 3 for QEC.Bounds.BPTCommutingProjectorModel.mem_regionSubsystem_selected_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:40.167289+00:00
-- url     : https://prove2.me/submissions/cae6ce81-0ad0-47a6-8f9a-55cf1efeaafa

import Mathlib
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_ef.hex_ef.Def_QEC_Bounds_GeometricLocalityTradeoff_Model
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {κ : Type v} [Fintype κ]
theorem solution (M : BPTCommutingProjectorModel L κ)
    (region : Finset L.Site) (site : L.Site) :
    site ∈ (M.regionSubsystem region).selected ↔ site ∈ region := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold site; try unfold M.regionSubsystem; try unfold region; first | tauto | simp_all | grind | aesop)
