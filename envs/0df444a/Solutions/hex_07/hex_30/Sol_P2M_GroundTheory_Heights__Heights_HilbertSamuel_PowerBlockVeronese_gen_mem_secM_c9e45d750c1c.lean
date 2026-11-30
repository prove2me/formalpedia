-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_gen_mem_secM_c9e45d750c1c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:57:17.280354+00:00
-- url     : https://prove2.me/submissions/6a7b8615-1c44-4329-88c5-44155afa4fd4

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
import Theorems.hex_57.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_one_mem_chartLat_f453aa7d055e
import Theorems.hex_20.hex_02.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_mul_monomial_mem_a45e68cc94e3
import Theorems.hex_2c.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_exists_split_2977c044f11c
import Theorems.hex_9b.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_secM_mul_14e246561169
import Theorems.hex_da.hex_94.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_mem_secM_one_256a148b07a9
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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
theorem _root_.solution {y : (Σ k, ι k) → Ω} {a : K → ℤ} {q r : ℕ} {w : Fin q → Ω} {d : Fin r → ℕ}
    {e : Fin r → Ω} {m N : ℕ} {v : Fin N → Ω} (hw : ∀ j, w j ∈ chartLat y a 1) (hd : ∀ i, d i ≤ m)
    (hbase : ∀ i (μ : Fin q → ℕ), d i + ∑ j, μ j = m → e i * ∏ j, w j ^ μ j ∈ Set.range v)
    (hfull : chartLat y a m ≤ AddSubgroup.closure (Set.range v)) :
    ∀ n, 1 ≤ n → ∀ i (μ : Fin q → ℕ), d i + ∑ j, μ j = m * n →
      e i * ∏ j, w j ^ μ j ∈ secM (addBlock y v) (blockDeg (none : Option K) n) := by
  have hV1 : AddSubgroup.closure (Set.range v) ≤ secM (addBlock y v) (blockDeg (none : Option K) 1) :=
    (AddSubgroup.closure_le _).mpr (by rintro _ ⟨t, rfl⟩; exact mem_secM_one v t)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro i μ h
    obtain ⟨t, ht⟩ := hbase i μ (by simpa using h)
    rw [← ht]
    exact mem_secM_one v t
  | succ n hn ih =>
    intro i μ h
    have h1 : m ≤ m * n := Nat.le_mul_of_pos_right m hn
    have h2 : m * (n + 1) = m * n + m := by ring
    have hi := hd i
    obtain ⟨ν, ν', rfl, hν⟩ := exists_split μ m (by
      have hs : ∑ j, μ j = m * (n + 1) - d i := by omega
      omega)
    have hs : ∑ j, (ν + ν') j = ∑ j, ν j + ∑ j, ν' j := by
      simp [Finset.sum_add_distrib]
    have hsplit : e i * ∏ j, w j ^ (ν + ν') j = (e i * ∏ j, w j ^ ν' j) * ∏ j, w j ^ ν j := by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      ring
    rw [hsplit]
    have hA := ih i ν' (by omega)
    have hB : ∏ j, w j ^ ν j ∈ secM (addBlock y v) (blockDeg (none : Option K) 1) := by
      have h3 := mul_monomial_mem (one_mem_chartLat y a) hw ν
      rw [one_mul, zero_add, hν] at h3
      exact hV1 (hfull h3)
    exact secM_mul hA hB
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
