-- Prove2me | solution 1 for MassDataLevelSSteps.Lh_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:42:03.513588+00:00
-- url     : https://prove2.me/submissions/0757aa33-c1fd-491b-8322-8ea8c0c2075d

import Mathlib
import Definitions.hex_ca.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviComp
import Definitions.hex_9f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ParabolicPreservesIsotropic
import Theorems.hex_bf.hex_03.Thm_MassDataLevelSSteps_parabolic_preserves_isotropic
import Theorems.hex_d6.hex_25.Thm_MassDataLevelSSteps_parabolic_maps_complement
import Theorems.hex_1e.hex_e6.Thm_MassDataLevelSSteps_Lh_apply
import Theorems.hex_28.hex_85.Thm_MassDataLevelSSteps_piW_piRest
import Theorems.hex_22.hex_da.Thm_MassDataLevelSSteps_piW_X
import Theorems.hex_36.hex_24.Thm_MassDataLevelSSteps_piW_add_rest
import Theorems.hex_ce.hex_84.Thm_MassDataLevelSSteps_piW_inW
import Theorems.hex_60.hex_4b.Thm_MassDataLevelSSteps_piW_inW_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {P : Frame E n r} {c : R ⊗[F] E} {T : F}
variable (P c)
variable {P c}
namespace MassDataLevelSSteps
theorem _root_.solution (ht : FrameTab (σ := σ) (J := J) P c T) {s : HA R σ J} (hs : s ∈ Ssub R σ J P)
    (hs' : s⁻¹ ∈ Ssub R σ J P) (v : Fin n → R ⊗[F] E) : Lh P c s (Lh P c s⁻¹ v) = v := by
  set w := piW (σ := σ) (J := J) P c v
  have hw := piW_inW (c := c) ht v
  set p := piW (σ := σ) (J := J) P c (lin R σ J s⁻¹ w)
  have hp := piW_inW (c := c) ht (lin R σ J s⁻¹ w)
  have e1 : Lh P c s⁻¹ v = p + piRest (σ := σ) (J := J) P c v := rfl
  have e2 : piW (σ := σ) (J := J) P c (p + piRest (σ := σ) (J := J) P c v) = p := by
    rw [map_add, piW_inW_eq ht hp, piW_piRest ht, add_zero]
  have e3 : piRest (σ := σ) (J := J) P c (p + piRest (σ := σ) (J := J) P c v) = piRest (σ := σ) (J := J) P c v := by
    have := piW_add_rest (σ := σ) (J := J) P c (p + piRest (σ := σ) (J := J) P c v)
    rw [e2] at this
    exact add_left_cancel this
  have hs'' : s⁻¹⁻¹ ∈ Ssub R σ J P := by rw [inv_inv]; exact hs
  have hx := parabolic_maps_complement ht hs'' hw
  have e4 : lin R σ J s p = w - lin R σ J s (piRest (σ := σ) (J := J) P c (lin R σ J s⁻¹ w)) := by
    have := piW_add_rest (σ := σ) (J := J) P c (lin R σ J s⁻¹ w)
    have e5 : p = lin R σ J s⁻¹ w - piRest (σ := σ) (J := J) P c (lin R σ J s⁻¹ w) :=
      eq_sub_of_add_eq this
    rw [e5, map_sub, lin_lin_inv R σ J s w]
  rw [e1, Lh_apply, e2, e3, e4, map_sub, piW_inW_eq ht hw, piW_X ht (parabolic_preserves_isotropic hs hx), sub_zero]
  exact piW_add_rest (σ := σ) (J := J) P c v
end MassDataLevelSSteps
