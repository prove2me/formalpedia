-- Prove2me | solution 1 for GlobalTheory.BK.exists_frob_eq_X_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:55:22.636985+00:00
-- url     : https://prove2.me/submissions/851f4bab-58ed-4a0a-ab04-3e14e89b6469

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulDescentPhiMemLatticeOfOrbitBound
import Theorems.hex_97.hex_fc.Thm_GlobalTheory_BK_wS_mul_le_add
import Theorems.hex_c3.hex_ec.Thm_GlobalTheory_BK_coeff_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e : ℕ} [Fact l.Prime]
namespace GlobalTheory.BK
theorem _root_.solution {F : K⟦X⟧} (hF : F ∈ S O K e) {s : ℕ} (hs : s ≤ e)
    (hd : (X : K⟦X⟧) ^ s ∣ F) : ∃ G ∈ S O K e, frob K l F = X ^ (s * l) * G := by
  have hl := (Fact.out : l.Prime).two_le
  refine ⟨PowerSeries.mk fun n => coeff (n + s * l) (frob K l F), ?_, ?_⟩
  · have key : ∀ n, ‖coeff n (PowerSeries.mk fun n => coeff (n + s * l) (frob K l F))‖ * wS K e n ≤
        ‖coeff (n / l + s) F‖ * wS K e (n / l + s) := by
      intro n
      rw [coeff_mk, coeff_frob]
      split_ifs with h
      · have h2 : l ∣ n := (Nat.dvd_add_left (dvd_mul_left l s)).1 h
        have h1 : (n + s * l) / l = n / l + s := Nat.add_mul_div_right _ _ (by omega)
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        obtain ⟨q, rfl⟩ := h2
        rw [Nat.mul_div_cancel_left q (by omega)]
        exact wS_mul_le_add hl hs q
      · rw [norm_zero, zero_mul]
        exact mul_nonneg (norm_nonneg _) (wS_nonneg e _)
    refine ⟨fun n => (key n).trans (hF.1 _), ?_⟩
    have ht : Tendsto (fun n : ℕ => n / l + s) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right _ _) (Nat.tendsto_div_const_atTop (by omega))
    exact squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (wS_nonneg e n)) key (hF.2.comp ht)
  · ext n
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_mk, Nat.sub_add_cancel h]
    · rw [coeff_frob]
      split_ifs with h'
      · obtain ⟨G, rfl⟩ := hd
        rw [coeff_X_pow_mul', if_neg]
        intro h''
        have : s * l ≤ n / l * l := Nat.mul_le_mul_right l h''
        have := Nat.div_mul_le_self n l
        omega
      · rfl
end GlobalTheory.BK
