-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.hAt_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:03:47.459636+00:00
-- url     : https://prove2.me/submissions/d1c95028-4138-4d00-a9c1-50e62d86126a

import Definitions.hex_14.hex_22.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfBiadditiveCross
import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Theorems.hex_ff.hex_a4.Thm_Formalism_BaseCaseIdentities_HasWt_zero
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_b8.hex_00.Thm_Formalism_L2_FormalSeriesBounds_VP_eval_two_points_eq_subst
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_60.hex_ba.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_pair_substitution_comm
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ : Type}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution {c : Fin dd → MvPowerSeries τ C} (hc : ∀ i, MvPowerSeries.constantCoeff (c i) = 0) :
    hAt Y c (fun _ => 0) = 0 := by
  have hA : MvPowerSeries.HasSubst (fun q : Fin 1 × Fin dd => c q.2) := by
    first
      | exact MvPowerSeries.HasSubst.of_constantCoeff_zero' (fun q => hc q.2)
      | exact MvPowerSeries.HasSubst.of_constantCoeff_nilpotent
          (fun q => by rw [hc q.2]; exact IsNilpotent.zero)
      | exact ⟨fun q => by rw [hc q.2]; exact IsNilpotent.zero,
          by first
            | exact fun d => Set.toFinite _
            | (simp only [Set.finite_coe_iff]; intro d; exact Set.toFinite _)
            | (simp; intro d; exact Set.toFinite _)⟩
  have h1 : MvPowerSeries.subst (P2 (pt C dd 0) (0 : Pt C 1 dd)) Y.h = 0 := by
    rw [← eval_two_points_eq_subst (m := 2) _ _ _ rfl]
    exact Y.gauge.ax1
  have h3 : hAt Y c (fun _ => 0) =
      MvPowerSeries.subst (fun q : Fin 1 × Fin dd => c q.2) (MvPowerSeries.subst (P2 (pt C dd 0) (0 : Pt C 1 dd)) Y.h) := by
    rw [subst_pair_substitution_comm]
    · unfold hAt
      congr 2
      · funext i
        first
          | simp [pt, MvPowerSeries.subst_X hA]
          | (unfold pt; simp [MvPowerSeries.subst_X hA])
          | rfl
      · funext i
        rw [Pi.zero_apply, ← MvPowerSeries.coe_substAlgHom hA, map_zero]
    all_goals first
      | exact hA
      | (intro i; simp [pt])
      | (intro i; rfl)
      | simp_all
      | skip
  rw [h3, h1, ← MvPowerSeries.coe_substAlgHom hA, map_zero]
end Formalism.L2.FormalSeriesBounds.VP
