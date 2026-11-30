-- Prove2me | solution 1 for GlobalTheory.PTypicalTangent.exists_pTypical_tangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:06:59.006682+00:00
-- url     : https://prove2.me/submissions/ed65faa7-0ccf-4262-b690-bc8d7a924b17

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
import Theorems.hex_66.hex_77.Thm_GlobalTheory_PTypicalTangent_lg_agree
import Theorems.hex_85.hex_58.Thm_GlobalTheory_PTypicalTangent_uniform_step
import Theorems.hex_7f.hex_5f.Thm_GlobalTheory_PTypicalTangent_exists_divisor
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_78.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTb_lg_agree
import Theorems.hex_70.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTb_unit_finsupp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.PTypicalTangent
theorem _root_.solution :
    (∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ),
      p.Prime → v (p : C) = 1 → ∀ (d : ℕ) (G : LogFGL v d) (u : Fin d → C),
      (∀ a, IsIntV v (u a)) →
      ∃ γ : Fin d → PowerSeries C, IsCurve v γ ∧ G.IsPTypical p γ ∧ tangent γ = u) := by
  intro C _ _ _ v p hp hvp d G u hu
  choose st hst1 hst2 using uniform_step G hp hvp
  have h0 : IsCurve v (fun a => PowerSeries.monomial 1 (u a)) := fun a => by
    refine ⟨?_, fun n => ?_⟩
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial]
      simp
    · rw [PowerSeries.coeff_monomial]
      split_ifs
      · exact hu a
      · simp [IsIntV]
  let g : ℕ → {g : Fin d → PowerSeries C // IsCurve v g} := fun n =>
    Nat.rec ⟨_, h0⟩ (fun n x => st n x) n
  have hg : ∀ n, g (n + 1) = st n (g n) := fun n => rfl
  have hstab : ∀ k j, k ≤ j → ∀ a m, m < max k 2 →
      PowerSeries.coeff m ((g j).1 a) = PowerSeries.coeff m ((g k).1 a) := by
    intro k j hkj a m hm
    induction j, hkj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [hg, hst1 j (g j) a m (by omega), ih]
  have hvan : ∀ l m a, 2 ≤ l → ¬ p ∣ l → l ∣ m → ∀ j, l + 1 ≤ j →
      PowerSeries.coeff m (G.lgCurve (g j).1 a) = 0 := by
    intro l m a h1 h2 h3 j hj
    induction j, hj using Nat.le_induction with
    | base => rw [hg, hst2, if_pos ⟨h1, h2, h3⟩]
    | succ j hj ih => rw [hg, hst2, ih, ite_self]
  let γ : Fin d → PowerSeries C := fun a =>
    PowerSeries.mk fun m => PowerSeries.coeff m ((g (m + 1)).1 a)
  have hγ : ∀ a m, PowerSeries.coeff m (γ a) = PowerSeries.coeff m ((g (m + 1)).1 a) :=
    fun a m => PowerSeries.coeff_mk _ _
  have hc : IsCurve v γ := fun a => by
    refine ⟨?_, fun n => ?_⟩
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hγ,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact ((g (0 + 1)).2 a).1
    · rw [hγ]; exact ((g (n + 1)).2 a).2 n
  refine ⟨γ, hc, fun a m hm => ?_, funext fun a => ?_⟩
  · rcases eq_or_ne m 0 with rfl | hm0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun b => (hc b).1)
        (fun b => (hc b).1) (G.lg_const a)
    · obtain ⟨l, h1, h2, h3⟩ := exists_divisor hp hm0 hm
      have hle : l ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h3
      have hag : PTAgree (m + 1) γ (g (m + 1)).1 := by
        intro b e he
        rw [PTb.unit_finsupp e] at he ⊢
        rw [Finsupp.degree_single] at he
        change PowerSeries.coeff (e ()) (γ b) = PowerSeries.coeff (e ()) ((g (m + 1)).1 b)
        rw [hγ, hstab (e () + 1) (m + 1) (by omega) b _ (by omega)]
      have := lg_agree G (fun b => (hc b).1) (fun b => ((g (m + 1)).2 b).1) (m + 1) hag a
        (Finsupp.single () m) (by rw [Finsupp.degree_single]; omega)
      exact this.trans (hvan l m a h1 h2 h3 (m + 1) (by omega))
  · show PowerSeries.coeff 1 (γ a) = u a
    rw [hγ, hstab 0 (1 + 1) (by omega) a 1 (by omega)]
    show PowerSeries.coeff 1 (PowerSeries.monomial 1 (u a)) = u a
    rw [PowerSeries.coeff_monomial, if_pos rfl]
end GlobalTheory.PTypicalTangent
