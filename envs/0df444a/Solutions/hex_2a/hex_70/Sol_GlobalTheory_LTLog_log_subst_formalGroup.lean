-- Prove2me | solution 1 for GlobalTheory.LTLog.log_subst_formalGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:41:39.570382+00:00
-- url     : https://prove2.me/submissions/46bd7f5f-056e-43a9-8be3-178e38f4552a

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Theorems.hex_d0.hex_07.Thm_GlobalTheory_LTLog_isLift_log
import Theorems.hex_c1.hex_1c.Thm_GlobalTheory_LTLog_constantCoeff_map_eq_zero
import Theorems.hex_d1.hex_38.Thm_GlobalTheory_LTLog_isLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GlobalTheory GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)
variable [Finite (IsLocalRing.ResidueField A)]
namespace GlobalTheory.LTLog
theorem _root_.solution :
    PowerSeries.subst (map (algebraMap A K) (lubinTateFormalGroup hπ hf).toPowerSeries)
        (log K hπ hf) =
      PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) K) (log K hπ hf) +
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) K) (log K hπ hf) := by
  have hf0 := constantCoeff_map_eq_zero K hf.constantCoeff_eq_zero
  have h1 := (isLift_log K hπ hf).comp hf0 hf0 (fun _ =>
    isLift_map K hf.constantCoeff_eq_zero
      (isLubinTateLift_lubinTateLift hπ hf hf (![1, 1] : Fin 2 → A)))
  have hX : ∀ i : Fin 2, IsLubinTateLift (PowerSeries.C (algebraMap A K π) * PowerSeries.X)
      (PowerSeries.map (algebraMap A K) f) (X i)
      (PowerSeries.subst (X i : MvPowerSeries (Fin 2) K) (log K hπ hf)) := by
    intro i
    have := (isLift_log K hπ hf).comp hf0 hf0 (fun _ => isLubinTateLift_X hf0 i)
    rwa [← PowerSeries.subst_def, ← PowerSeries.subst_def,
      PowerSeries.subst_X (PowerSeries.HasSubst.X i)] at this
  have hℓ : constantCoeff (X 0 + X 1 : MvPowerSeries (Fin 2) K) = 0 := by simp
  refine (existsUnique_eigen K hπ hf hℓ).unique ⟨?_, h1.2.2⟩ ⟨?_, ?_⟩
  · have h2 := h1.2.1
    have e : map (algebraMap A K) (sum₂ (![1, 1] : Fin 2 → A)) =
        (X 0 + X 1 : MvPowerSeries (Fin 2) K) := by
      rw [linearForm_fin_two]
      simp
    rw [e, ← PowerSeries.subst_def, ← PowerSeries.subst_def,
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hℓ)] at h2
    exact h2
  · rw [add_sub_add_comm]
    exact le_trans (le_min (hX 0).2.1 (hX 1).2.1) min_order_le_add
  · have e := fun i => (hX i).2.2
    have e0 := e 0
    have e1 := e 1
    rw [powerSeries_subst_C_mul_X (PowerSeries.HasSubst.of_constantCoeff_zero (hX _).1)] at e0 e1
    rw [subst_add (hasSubst_substEach hf0), ← e0, ← e1, powerSeries_subst_C_mul_X
      (PowerSeries.HasSubst.of_constantCoeff_zero (by rw [map_add, (hX 0).1, (hX 1).1, add_zero])),
      mul_add]
end GlobalTheory.LTLog
