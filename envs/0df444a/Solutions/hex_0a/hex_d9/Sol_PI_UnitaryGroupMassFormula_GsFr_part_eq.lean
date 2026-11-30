-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.part_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:50:39.688966+00:00
-- url     : https://prove2.me/submissions/3cebc4d1-781a-45d4-b3d8-b7ddcc838959

import Definitions.hex_dc.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermXGen
import Definitions.hex_5c.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PartEq
import Theorems.hex_e5.hex_a7.Thm_PI_UnitaryGroupMassFormula_GsFr_N_wb
import Theorems.hex_71.hex_51.Thm_PI_UnitaryGroupMassFormula_GsFr_X_wb_zero
import Theorems.hex_68.hex_6d.Thm_PI_UnitaryGroupMassFormula_GsFr_fix_X
import Theorems.hex_36.hex_b2.Thm_PI_UnitaryGroupMassFormula_GsFr_uw_X
import Theorems.hex_18.hex_df.Thm_PI_UnitaryGroupMassFormula_GsFr_uw_inWb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {h m : B.Mat k r} (hh : h ∈ UWset k r z)
    (hm : m ∈ Nset k r) (hX : ∀ a : Fin r, (h * m) *ᵥ bvec (eI k r a) = bvec (eI k r a))
    {w w' x x' : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w) (hw' : inWb k r w') (hx : x ∈ Xsp k r)
    (hx' : x' ∈ Xsp k r) (e : (h * m) *ᵥ (w + x) = w' + x') : h *ᵥ w = w' := by
  rw [mulVec_add, fix_X hX hx, ← mulVec_mulVec] at e
  have hmw := N_wb hm hw
  have e2 : m *ᵥ w = w + (m *ᵥ w - w) := by abel
  rw [e2, mulVec_add, uw_X hz hh hmw] at e
  have hd : h *ᵥ w - w' = x' - x - (m *ᵥ w - w) := by
    calc h *ᵥ w - w' = (h *ᵥ w + (m *ᵥ w - w) + x) - w' - (m *ᵥ w - w) - x := by abel
      _ = (w' + x') - w' - (m *ᵥ w - w) - x := by rw [e]
      _ = x' - x - (m *ᵥ w - w) := by abel
  have hX0 : h *ᵥ w - w' ∈ Xsp k r := by
    rw [hd]; exact Submodule.sub_mem _ (Submodule.sub_mem _ hx' hx) hmw
  have hW0 : inWb k r (h *ᵥ w - w') := by
    intro i hi; simp [uw_inWb hz hh hw i hi, hw' i hi]
  exact sub_eq_zero.1 (X_wb_zero hX0 hW0)
end PI.UnitaryGroupMassFormula.GsFr
