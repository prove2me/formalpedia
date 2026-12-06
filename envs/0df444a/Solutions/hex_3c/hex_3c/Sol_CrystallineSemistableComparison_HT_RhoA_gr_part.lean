-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.RhoA.gr_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:45:54.669554+00:00
-- url     : https://prove2.me/submissions/438cde56-4eea-4f9f-aeaa-2cfbfe001618

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
import Definitions.hex_4a.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedTrans
import Definitions.hex_60.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RhoExA
import Theorems.hex_7c.hex_1f.Thm_CrystallineSemistableComparison_HT_RhoA_pow_tf
import Theorems.hex_bf.hex_30.Thm_GlobalTheory_CompanionTheory_LiftLat_gen
import Theorems.hex_9d.hex_8a.Thm_GlobalTheory_CompanionTheory_LiftLat_mem_some
import Theorems.hex_d5.hex_60.Thm_GlobalTheory_CompanionTheory_LiftLat_sqMk_eq_zero
import Theorems.hex_67.hex_3e.Thm_GlobalTheory_CompanionTheory_LimLift_pow_tf
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_ea.hex_26.Thm_GlobalTheory_LogCris_Thick_pdPow_anti
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.RhoA
open Pb GlobalTheory.CompanionTheory.LiftLat
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
namespace CrystallineSemistableComparison.HT.RhoA
theorem _root_.solution (c : b.R) (r : ℕ)
    (hT : ∀ (r : ℤ) (T : Q.FullSubcategory) (x : (sP Q).A.obj T), c • x ∈ (sFil Q r).S T → x ∈ (sFil Q r).S T) (j k : ℕ)
    (h1 : ∀ (x : HG Q r (j + 1)) (n : ℕ), c ^ n • x = 0 → c ^ k • x = 0)
    (h2 : ∀ x : HG Q r j, (∀ n : ℕ, ∃ y, x = c ^ n • y) → c ^ k • x = 0)
    (h3 : ∀ x : ℕ → HG Q r j, (∀ n, ∃ y, x (n + 1) - x n = c ^ n • y) → ∃ z : HG Q r j, ∀ n, ∃ y, z - c ^ k • x n = c ^ n • y) :
    (∀ x : ∀ n, HGm Q (c ^ n) r j, (∀ n, trG Q c n r j (x (n + 1)) = x n) →
      ∃ z : HG Q r j, ∀ n, redG' Q (c ^ n) r j z = c ^ (2 * k) • x n) ∧
    ∀ z : HG Q r j, (∀ n, redG' Q (c ^ n) r j z = 0) → c ^ k • z = 0 := by
  have hle : ∀ T : Q.FullSubcategory, (sFil Q ((r : ℤ) + 1)).S T ≤ (sFil Q r).S T := fun T => T.obj.pdPow_anti (Nat.le_succ r)
  let red := fun n : ℕ => sqLe (a := sFil Q r) (b := sFil Q ((r : ℤ) + 1)) (a' := stdI Q (some (r : ℤ)) (c ^ n))
    (b' := stdI Q (some ((r : ℤ) + 1)) (c ^ n)) (fun _ => le_sup_left) fun _ => le_sup_left
  let tr := fun n : ℕ => sqLe (stdI_le Q (some (r : ℤ)) c n) (stdI_le Q (some ((r : ℤ) + 1)) c n)
  refine gen (G := fun n => sq (stdI Q (some (r : ℤ)) (c ^ n)) (stdI Q (some ((r : ℤ) + 1)) (c ^ n))) c red tr
    (fun n T => (red n).τ T) (fun n T => (tr n).τ T) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_ ?_ ?_ ?_ j k h1 h2 h3
  · intro n T x
    obtain ⟨y, hy, rfl⟩ := sq_surj _ _ x
    rfl
  · intro n T y
    obtain ⟨y, hy, rfl⟩ := sq_surj _ _ y
    obtain ⟨u, hu⟩ := (mem_some Q r _ T y).1 hy
    refine ⟨sqMk _ _ _ hu, (sq_eq _ _ (Ideal.mem_sup_left hu) hy).2 ((mem_some Q _ _ T _).2 ⟨-u, ?_⟩)⟩
    rw [smul_neg, show y - c ^ n • u - y - -(c ^ n • u) = 0 by abel]
    exact zero_mem _
  · intro n T x
    obtain ⟨w, hw, rfl⟩ := sq_surj _ _ x
    have e1 : (red n).τ T (sqMk _ _ w hw) = 0 ↔ w ∈ (stdI Q (some ((r : ℤ) + 1)) (c ^ n)).S T :=
      sqMk_eq_zero (stdI Q (some (r : ℤ)) (c ^ n)) _ w (Ideal.mem_sup_left hw)
    refine e1.trans ((mem_some Q _ _ T w).trans ⟨?_, ?_⟩)
    · rintro ⟨y, hy⟩
      have hy' : y ∈ (sFil Q r).S T := pow_tf Q c r (hT r) n T y (by
        have := sub_mem hw (hle T hy)
        rwa [sub_sub_cancel] at this)
      exact ⟨sqMk _ _ y hy', (sq_eq _ _ hw (Submodule.smul_of_tower_mem _ _ hy')).2 hy⟩
    · rintro ⟨y, h⟩
      obtain ⟨y, hy, rfl⟩ := sq_surj _ _ y
      exact ⟨y, (sq_eq _ _ hw (Submodule.smul_of_tower_mem _ _ hy)).1 h⟩
  · intro T x hx
    obtain ⟨w, hw, rfl⟩ := sq_surj _ _ x
    have e2 := (sqMk_eq_zero _ _ (c • w) (Submodule.smul_of_tower_mem _ _ hw)).1 hx
    exact (sqMk_eq_zero _ _ w hw).2 (hT _ T w e2)
end CrystallineSemistableComparison.HT.RhoA
