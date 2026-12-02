-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_proof_e1f596b5eff1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:15:50.474597+00:00
-- url     : https://prove2.me/submissions/2f0b70cb-c50c-407e-a6e2-f076485d8110

import Mathlib
import Definitions.hex_56.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBigIffGenDeg
import Definitions.hex_d6.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatRank
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_18.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKodairaSection
import Definitions.hex_c2.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBigIffGenDeg
import Theorems.hex_72.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_charZero_of_isArithVar_aad0679e600e
import Theorems.hex_6e.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BigIffGenDeg_coord_ne_zero_of_isArithVar_97cc3665c955
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_11.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_nefOnGenericDeg_of_semipos_9ec4f9edb667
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BigIffGenDeg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BigIffGenDeg
theorem _root_.solution (hN : NefOnGenericOfSemipos.Statement)
    (hD : GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement)
    (hL : SectionLatticeFinite.Statement) (hR : ChartLatRank.Statement)
    (hA : NefSectionsAsymptotic.Statement) : BigIffGenDeg.Statement := by
  intro K _ ι _ Ω _ y D M P₀ hD1 har hP0 hs
  have := charZero_of_isArithVar har
  have hy := coord_ne_zero_of_isArithVar har
  obtain ⟨C, hC⟩ := hA K ι Ω y D M.a hD1 har (nefOnGenericDeg_of_semipos hN hD hP0 hs)
  set δ : ℝ := (genDeg (mCoordIdeal y) D M.a : ℝ) with hδdef
  set F : ℝ := (D.factorial : ℝ) with hFdef
  have hF : 0 < F := by positivity
  set r : ℕ → ℕ := fun n => Module.finrank ℤ (AddSubgroup.toIntSubmodule (chartLat y M.a n)) with hrdef
  have hrank : ∀ n : ℕ, |(r n : ℝ) - δ * (n : ℝ) ^ D / F| ≤ C * ((n : ℝ) + 1) ^ (D - 1) := fun n => by
    simp only [hrdef]
    rw [hR K ι Ω y M.a n hy]
    exact hC n
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hrank 0)
    simpa using this
  have hpow : ∀ x : ℝ, 1 ≤ x → (x + 1) ^ (D - 1) ≤ 2 ^ (D - 1) * x ^ (D - 1) := fun x hx => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hsplit : ∀ x : ℝ, x ^ D = x * x ^ (D - 1) := fun x => by
    rw [← pow_succ']
    congr 1
    omega
  have hδ0 : (0 : ℤ) < genDeg (mCoordIdeal y) D M.a ↔ 0 < δ := by
    rw [hδdef]
    exact_mod_cast Iff.rfl
  rw [hδ0]
  constructor
  · rintro ⟨c, hc, j, hj, hev⟩
    by_contra hδ
    push Not at hδ
    set B : ℝ := C * 2 ^ (D - 1) * (j : ℝ) ^ (D - 1) with hB
    obtain ⟨n, ⟨q, s, hcq, hli, hmem⟩, hnN⟩ :=
      (hev.and (eventually_ge_atTop (max 1 (⌈B / c⌉₊ + 1)))).exists
    have hn1 : 1 ≤ n := le_of_max_le_left hnN
    have hnB : B < c * n := by
      have h1 : B / c < n := by
        have := Nat.le_ceil (B / c)
        have h2 : ((⌈B / c⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hnN
        push_cast at h2
        linarith
      rwa [div_lt_iff₀ hc, mul_comm] at h1
    set p := AddSubgroup.toIntSubmodule (chartLat y M.a (j * n))
    have : Module.Finite ℤ p := Module.Finite.iff_fg.mpr (by
      have := hL K ι Ω y M.a (j * n) hy
      exact (Submodule.fg_iff_addSubgroup_fg _).mpr this)
    have hle : q ≤ r (j * n) := by
      have hli' : LinearIndependent ℤ (fun i => (⟨s i, hmem i⟩ : p)) :=
        LinearIndependent.of_comp p.subtype hli
      simpa using hli'.fintype_card_le_finrank
    have hjn : (1 : ℝ) ≤ ((j * n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hup : (r (j * n) : ℝ) ≤ B * (n : ℝ) ^ (D - 1) := by
      have h1 := le_of_abs_le (hrank (j * n))
      have h2 : δ * ((j * n : ℕ) : ℝ) ^ D / F ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hδ (by positivity)) hF.le
      have h3 := mul_le_mul_of_nonneg_left (hpow _ hjn) hC0
      have h4 : C * (2 ^ (D - 1) * ((j * n : ℕ) : ℝ) ^ (D - 1)) = B * (n : ℝ) ^ (D - 1) := by
        rw [hB]; push_cast; rw [mul_pow]; ring
      linarith
    have hq : c * (n : ℝ) ^ D ≤ B * (n : ℝ) ^ (D - 1) :=
      hcq.trans ((by exact_mod_cast hle : (q : ℝ) ≤ r (j * n)).trans hup)
    rw [hsplit, ← mul_assoc] at hq
    have hpos : 0 < (n : ℝ) ^ (D - 1) := by positivity
    exact absurd (le_of_mul_le_mul_right hq hpos) (not_le.mpr hnB)
  · intro hδ
    refine ⟨δ / (2 * F), by positivity, 1, le_rfl, ?_⟩
    set N : ℝ := 2 * F * C * 2 ^ (D - 1) / δ with hN'
    filter_upwards [eventually_ge_atTop (max 1 ⌈N⌉₊)] with n hnN
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hnN
    have hnN' : N ≤ n := (Nat.le_ceil N).trans (by exact_mod_cast le_of_max_le_right hnN)
    set p := AddSubgroup.toIntSubmodule (chartLat y M.a n)
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (le_refl (Module.finrank ℤ p))
    refine ⟨_, fun i => (f i : Ω), ?_, hf.map' p.subtype (Submodule.ker_subtype p), fun i => by
      rw [one_mul]; exact (f i).2⟩
    have h1 := neg_le_of_abs_le (hrank n)
    have h2 := mul_le_mul_of_nonneg_left (hpow _ hn1) hC0
    have h3 : C * 2 ^ (D - 1) ≤ δ / (2 * F) * n := by
      rw [hN', div_le_iff₀ hδ] at hnN'
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h4 : C * 2 ^ (D - 1) * (n : ℝ) ^ (D - 1) ≤ δ / (2 * F) * (n : ℝ) ^ D := by
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    change δ / (2 * F) * (n : ℝ) ^ D ≤ (r n : ℝ)
    linear_combination h1 + h2 + h4
end GroundTheory.Heights₂.Heights.HilbertSamuel.BigIffGenDeg
