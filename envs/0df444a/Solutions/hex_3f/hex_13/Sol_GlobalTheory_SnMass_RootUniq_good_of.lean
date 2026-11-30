-- Prove2me | solution 1 for GlobalTheory.SnMass.RootUniq.good_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:44:41.924607+00:00
-- url     : https://prove2.me/submissions/fa44ad9e-e5ce-4b03-ba17-1ee0eaa3272f

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
import Theorems.hex_8b.hex_a7.Thm_GlobalTheory_SnMass_RootUniq_mem_S
import Theorems.hex_46.hex_8c.Thm_Formalism_QuantumDeterminants_gInv
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup
import Theorems.hex_49.hex_b3.Thm_GlobalTheory_Amp_RootMove_det_Hpk
import Theorems.hex_13.hex_4d.Thm_GlobalTheory_Amp_RootMove_unit_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
variable {k r : ℕ}
namespace GlobalTheory.SnMass.RootUniq
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {n n' g : Mat k r}
    (hn : n ∈ Nset k r) (hn' : n' ∈ Nset k r) (hg : n * g * n' ∈ GG k r) (hG : Gf k r z z' (n * g * n') ≠ 0) :
    g ∈ GG k r ∧ Gf k r z z' g ≠ 0 := by
  refine ⟨?_, by rwa [gInv k r z z' hz hz' _ (mem_S z hn) _ (mem_S z' hn')] at hG⟩
  have G := uHGroup _ _ (det_Hpk (k := k) (r := r))
  have e : g = n⁻¹ * (n * g * n') * n'⁻¹ := by
    rw [Matrix.mul_assoc n, Matrix.nonsing_inv_mul_cancel_left _ _ (unit_det hn.1),
      Matrix.mul_nonsing_inv_cancel_right _ _ (unit_det hn'.1)]
  rw [e]
  exact G.2.1 _ (G.2.1 _ (G.2.2 _ hn.1).2 _ hg) _ (G.2.2 _ hn'.1).2
end GlobalTheory.SnMass.RootUniq
