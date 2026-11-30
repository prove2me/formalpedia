-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_exists_nat_mul_mem_adjoin_int_7e10e0821ae9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:36:24.865249+00:00
-- url     : https://prove2.me/submissions/bc8a7bda-ce75-46a0-b234-a09766cafa7a

import Mathlib
import Definitions.hex_66.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRational
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.NmSectionsRationalProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.NmSectionsRationalProof
theorem _root_.solution [CharZero Ω] {S : Set Ω} {x : Ω} (hx : x ∈ Algebra.adjoin ℚ S) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : Ω) * x ∈ Algebra.adjoin ℤ S := by
  have hnat : ∀ (n : ℕ) {z : Ω}, z ∈ Algebra.adjoin ℤ S → (n : Ω) * z ∈ Algebra.adjoin ℤ S :=
    fun n z hz => Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ n) hz
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact ⟨1, le_rfl, by simpa using Algebra.subset_adjoin hz⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    have hq : (q.den : Ω) * algebraMap ℚ Ω q = (q.num : Ω) := by
      rw [eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]
    rw [hq]
    exact Subalgebra.intCast_mem _ _
  | add u v _ _ hu hv =>
    obtain ⟨n₁, h₁, hu⟩ := hu
    obtain ⟨n₂, h₂, hv⟩ := hv
    refine ⟨n₁ * n₂, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    have : ((n₁ * n₂ : ℕ) : Ω) * (u + v) = (n₂ : Ω) * ((n₁ : Ω) * u) + (n₁ : Ω) * ((n₂ : Ω) * v) := by
      push_cast; ring
    rw [this]
    exact add_mem (hnat _ hu) (hnat _ hv)
  | mul u v _ _ hu hv =>
    obtain ⟨n₁, h₁, hu⟩ := hu
    obtain ⟨n₂, h₂, hv⟩ := hv
    refine ⟨n₁ * n₂, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    have : ((n₁ * n₂ : ℕ) : Ω) * (u * v) = ((n₁ : Ω) * u) * ((n₂ : Ω) * v) := by
      push_cast; ring
    rw [this]
    exact Subalgebra.mul_mem _ hu hv
end GroundTheory.Heights₂.Heights.HilbertSamuel.NmSectionsRationalProof
