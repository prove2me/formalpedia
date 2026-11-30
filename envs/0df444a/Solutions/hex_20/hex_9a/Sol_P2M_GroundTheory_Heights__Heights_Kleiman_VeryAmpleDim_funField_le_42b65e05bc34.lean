-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleDim_funField_le_42b65e05bc34
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T08:21:07.263812+00:00
-- url     : https://prove2.me/submissions/82d873d2-efd7-43c3-8d90-34313380bc4d

import Mathlib
import Definitions.hex_48.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleDimSt
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_1d.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDimTie
import Definitions.hex_04.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleDim
import Theorems.hex_1f.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleDim_mem_sub_of_mem_secs_9323478d1234
import Theorems.hex_c2.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleDim_mem_funField_of_mem_chartRing_f686adb35fde

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial AmpleAffineGen
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleDim
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleDim
theorem _root_.solution (Nb : LineBundle k x) {r : ℕ} {h : Fin (r + 1) → Ω}
    (hv : IsVeryAmpleBy Nb.toSubSystem h) {i : Fin (N + 1)} (hi : x i ≠ 0) :
    funField (k := k) h ≤ funField (k := k) x := by
  show IntermediateField.adjoin k _ ≤ _
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, l, hj, rfl⟩
  obtain ⟨Q', hQ'⟩ := Nb.invertible (singleChart hi)
  have hone : (1 : Ω) ∈ Nb.sub (singleChart hi) * Q' := by
    rw [hQ']; exact Submodule.one_le.mp le_rfl
  obtain ⟨q, hq, hq0⟩ : ∃ q ∈ Q', q ≠ 0 := by
    by_contra hc
    push Not at hc
    have hbot : Q' = ⊥ := (Submodule.eq_bot_iff _).mpr hc
    rw [hbot, Submodule.mul_bot] at hone
    exact one_ne_zero ((Submodule.mem_bot _).mp hone)
  have hmem : ∀ l, h l * q ∈ chartRing k x (singleChart hi) := by
    intro l
    have hl := Submodule.mul_mem_mul (mem_sub_of_mem_secs (hv.mem_secs l) (singleChart hi)) hq
    rw [hQ'] at hl
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp hl
    rw [← ha]
    exact a.2
  have e : h l / h j = (h l * q) / (h j * q) := (mul_div_mul_right _ _ hq0).symm
  rw [e]
  exact div_mem (mem_funField_of_mem_chartRing hi (hmem l)) (mem_funField_of_mem_chartRing hi (hmem j))
end GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleDim
