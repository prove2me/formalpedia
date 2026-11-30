-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich.tends_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:46:19.04642+00:00
-- url     : https://prove2.me/submissions/4f56967b-fcb3-48f1-ba1a-0bb45cc64540

import Definitions.hex_81.hex_34.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeichDef
import Definitions.hex_d2.hex_b1.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeich2
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_ee.hex_f8.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Ord_mono
import Theorems.hex_95.hex_2c.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_add
import Theorems.hex_18.hex_45.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_neg
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePKeyTeich
open RowTiePKey RowTiePE0
section Lim
variable {C : Type} [Field C] {V : VF C} {n : ℕ}
private theorem exists_ge_character_germs (x : C) : ∃ B : ℝ, V.Ge B x := by
  by_cases h : V.v x = ⊤
  · exact ⟨0, show ((0 : ℝ) : WithTop ℝ) ≤ V.v x by rw [h]; exact le_top⟩
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h
    exact ⟨r, show ((r : ℝ) : WithTop ℝ) ≤ V.v x from le_of_eq hr⟩
private theorem tends_mul' {s t : ℕ → C} {x y : C} (hs : Tends V s x) (ht : Tends V t y) :
    Tends V (fun k => s k * t k) (x * y) := by
  obtain ⟨Bx, hBx⟩ := exists_ge_character_germs (V := V) x
  obtain ⟨By, hBy⟩ := exists_ge_character_germs (V := V) y
  unfold Tends at hs ht ⊢
  intro w
  obtain ⟨n1, hn1⟩ := ht By
  obtain ⟨n2, hn2⟩ := ht (w - Bx)
  obtain ⟨n3, hn3⟩ := hs (w - By)
  refine ⟨max n1 (max n2 n3), fun k hk => ?_⟩
  have h1 : n1 ≤ k := le_trans (le_max_left _ _) hk
  have h2 : n2 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have h3 : n3 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have ht' : V.Ge By (t k) := by
    have e : t k = y + -(y - t k) := by ring
    rw [e]
    exact hBy.add (hn1 k h1).neg
  show V.Ge w (x * y - s k * t k)
  have e : x * y - s k * t k = x * (y - t k) + (x - s k) * t k := by ring
  rw [e]
  exact VF.Ge.add ((hBx.mul (hn2 k h2)).mono (by linarith)) (((hn3 k h3).mul ht').mono (by linarith))
private theorem tends_finset_sum {ι : Type} (S : Finset ι) {f : ι → ℕ → C} {g : ι → C}
    (h : ∀ i ∈ S, Tends V (f i) (g i)) : Tends V (fun k => ∑ i ∈ S, f i k) (∑ i ∈ S, g i) := by
  unfold Tends at h ⊢
  intro w
  choose! n0 hn0 using fun i hi => h i hi w
  refine ⟨S.sup n0, fun k hk => ?_⟩
  show V.Ge w (∑ i ∈ S, g i - ∑ i ∈ S, f i k)
  rw [← Finset.sum_sub_distrib]
  exact VF.Ge.sum fun i hi => hn0 i hi k (le_trans (Finset.le_sup hi) hk)
end Lim
end RowTiePKeyTeich
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich
open RowTiePKey RowTiePE0
variable {C : Type} [Field C] {V : VF C} {n : ℕ}
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich
theorem _root_.solution {s t : ℕ → Matrix (Fin n) (Fin n) C} {x y : Matrix (Fin n) (Fin n) C}
    (hs : ∀ i j, Tends V (fun k => s k i j) (x i j)) (ht : ∀ i j, Tends V (fun k => t k i j) (y i j)) (i j : Fin n) :
    Tends V (fun k => (s k * t k) i j) ((x * y) i j) := by
  simp only [Matrix.mul_apply]
  exact tends_finset_sum (f := fun m k => s k i m * t k m j) (g := fun m => x i m * y m j) Finset.univ
    (fun m _ => tends_mul' (hs i m) (ht m j))
end Formalism.L2.FormalSeriesBounds.RowTiePKeyTeich
