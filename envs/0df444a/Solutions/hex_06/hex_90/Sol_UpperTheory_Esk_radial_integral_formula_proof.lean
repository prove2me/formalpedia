-- Prove2me | solution 1 for UpperTheory.Esk.radial_integral_formula_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:56:54.173624+00:00
-- url     : https://prove2.me/submissions/75e0f484-7368-4e2f-a8ca-cae4b6568281

import Definitions.hex_88.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ConjNeOne
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExistsFix
import Definitions.hex_3f.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition
import Theorems.hex_5a.hex_46.Thm_UpperTheory_Esk_RadialIntegralLemmas_F_conj
import Theorems.hex_19.hex_ba.Thm_UpperTheory_Esk_RadialIntegralLemmas_comp_smul
import Theorems.hex_5f.hex_13.Thm_UpperTheory_Esk_RadialIntegralLemmas_F_rot
import Theorems.hex_b3.hex_1e.Thm_UpperTheory_Esk_RadialIntegralLemmas_rot_of_fix
import Theorems.hex_9d.hex_a4.Thm_UpperTheory_Esk_RadialIntegralLemmas_dualNumber_unit_mul_decomposition
import Theorems.hex_9d.hex_ed.Thm_UpperTheory_Esk_RadialIntegralLemmas_exists_fix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory.Esk.RadialIntegralLemmas
namespace UpperTheory.Esk
theorem _root_.solution : UpperTheory.Esk.B1a → UpperTheory.Esk.B1b → UpperTheory.Esk.B1c → UpperTheory.Esk.B2 → UpperTheory.Esk.B6 → UpperTheory.Esk.B4 := by
  intro h1 h2 h3 h22 h6 k hk g hg
  obtain ⟨z0, hz0⟩ := exists_fix g hg
  have h3' := h3
  unfold B1c at h3'
  obtain ⟨h, -, -, hh⟩ := h3'.2.2.2.2.2 z0
  set m := h⁻¹ * g * h with hm_def
  have hmi : m • iP = iP := by
    rw [hm_def, mul_smul, mul_smul, hh, hz0, ← hh, inv_smul_smul]
  obtain ⟨e11, e10⟩ := rot_of_fix m hmi
  have hmv : m.val = (h⁻¹).val * g.val * h.val := by
    rw [hm_def, Units.val_mul, Units.val_mul]
  have htr : g.val.trace = m.val.trace := by
    rw [hmv, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hdt : g.val.det = m.val.det := by
    rw [hmv, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
  set a := m 0 0 with ha
  set b := m 0 1 with hb_def
  have htr' : m.val.trace = 2 * a := by rw [Matrix.trace_fin_two]; change m 0 0 + m 1 1 = _; rw [e11]; ring
  have hdt' : m.val.det = a ^ 2 + b ^ 2 := by rw [det_eq, e11, e10]; ring
  have hb : b ≠ 0 := by
    intro h0
    rw [htr, hdt, htr', hdt', h0] at hg
    nlinarith
  obtain ⟨hI, hJ⟩ := F_rot h1 h2 h3 h22 h6 k hk m a b rfl rfl (by rw [e10]) (by rw [e11]) hb
  have hF : ∀ z, F k m z = F k g (h • z) := fun z => F_conj h2 k g h z
  obtain ⟨hc1, hc2⟩ := comp_smul h1 h (F k g)
  change Integrable (F k g) ∧ ∫ z, F k g z = _
  rw [htr, hdt, htr', hdt', ← dualNumber_unit_mul_decomposition k (by omega) a b hb, ← hJ, ← hc2]
  have hF' : (fun z => F k g (h • z)) = F k m := funext fun z => (hF z).symm
  refine ⟨hc1.1 (hF' ▸ hI), ?_⟩
  rw [hF']
end UpperTheory.Esk
