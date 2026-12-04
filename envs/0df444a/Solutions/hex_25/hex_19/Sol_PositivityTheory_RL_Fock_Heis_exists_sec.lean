-- Prove2me | solution 1 for PositivityTheory.RL.Fock.Heis.exists_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:03:50.379182+00:00
-- url     : https://prove2.me/submissions/158f5636-9b60-4905-b67f-5d514eb5ed3a

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_e7.hex_16.Thm_PositivityTheory_RL_Fock_Heis_lam_neg
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open PositivityTheory.RL.Fock.Heis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [Fintype L] (H : Heis V L) [FiniteDimensional ℝ V]
namespace PositivityTheory.RL.Fock.Heis
theorem _root_.solution : ∃ s : V →L[ℝ] (L → ℂ), (∀ y, H.v (s y) = 0) ∧ (∀ y, H.v (I • s y) = y) ∧
    ∀ k, H.v k = 0 → s (H.v (I • k)) = k := by
  let T : LinearMap.ker H.v →ₗ[ℝ] V := (H.v.comp (mulI L)).comp (LinearMap.ker H.v).subtype
  have hT : ∀ k, T k = H.v (I • k.1) := fun k => rfl
  have hi : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    by_contra hne
    have := H.lam_neg k.2 (fun e => hne (Subtype.ext e))
    rw [← hT, hk, map_zero] at this
    exact lt_irrefl _ this
  have hd : Module.finrank ℝ (LinearMap.ker H.v) = Module.finrank ℝ V :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) H.dim
  let e := LinearMap.linearEquivOfInjective T hi hd
  refine ⟨LinearMap.toContinuousLinearMap ((LinearMap.ker H.v).subtype.comp e.symm.toLinearMap),
    fun y => (e.symm y).2, fun y => e.apply_symm_apply y, fun k hk => ?_⟩
  exact congrArg Subtype.val (e.symm_apply_apply ⟨k, hk⟩)
end PositivityTheory.RL.Fock.Heis
