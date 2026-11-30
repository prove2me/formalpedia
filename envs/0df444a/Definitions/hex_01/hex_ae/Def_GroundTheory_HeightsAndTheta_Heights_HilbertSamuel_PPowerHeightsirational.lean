-- Prove2me | Definitions.hex_01.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerHeightsirational
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerHeightsirational
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:39:07.928329+00:00
-- url     : https://prove2.me/theorems/01ae40cc-0704-4af6-a2a5-0d4e80cb19cf
-- title:
--   PPower Heightsirational
-- statement:
--   Definitions and structural lemmas for PPower Heightsirational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerHeightsirational.lean

import Mathlib
import Definitions.hex_62.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerHeightsirational
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_3e.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartDenominator
import Definitions.hex_88.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNefGeneric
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
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace PowerHeightsirational
set_option linter.unusedSectionVars false
section Lattices
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
def InLat (y : (Σ k, ι k) → Ω) (α : K → ℤ) (x : Ω) : Prop :=
  ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → x * ∏ k, y ⟨k, c k⟩ ^ (-(α k)) ∈ chartRingZ y c
end Lattices
section Forms
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
theorem homog_zero (a : K → ℕ) : IsMultiHomog (0 : MRing ι) a := by
  intro m hm
  simp at hm
theorem homog_one : IsMultiHomog (1 : MRing ι) 0 := by
  intro m hm k
  rw [MvPolynomial.support_one, Finset.mem_singleton] at hm
  subst hm
  simp
theorem homog_add {f g : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f + g) a := by
  classical
  intro m hm k
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  exacts [hf m h k, hg m h k]
theorem homog_neg {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) : IsMultiHomog (-f) a := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hf m hm
theorem homog_mul {f g : MRing ι} {a b : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g b) :
    IsMultiHomog (f * g) (a + b) := by
  classical
  intro m hm k
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, hf m1 hm1 k, hg m2 hm2 k, Pi.add_apply]
theorem blockDeg_zero (k₀ : K) : blockDeg k₀ 0 = 0 := by
  funext k
  simp [blockDeg]
theorem blockDeg_add (k₀ : K) (s t : ℕ) : blockDeg k₀ s + blockDeg k₀ t = blockDeg k₀ (s + t) := by
  funext k
  simp only [blockDeg, Pi.add_apply]
  split_ifs <;> simp
theorem homog_mul_block {k₀ : K} {f g : MRing ι} {s t : ℕ} (hf : IsMultiHomog f (blockDeg k₀ s))
    (hg : IsMultiHomog g (blockDeg k₀ t)) : IsMultiHomog (f * g) (blockDeg k₀ (s + t)) :=
  blockDeg_add k₀ s t ▸ homog_mul hf hg
theorem homog_one_block (k₀ : K) : IsMultiHomog (1 : MRing ι) (blockDeg k₀ 0) :=
  (blockDeg_zero k₀).symm ▸ homog_one
def blockFrac (Y : (Σ k, ι k) → Ω) (k₀ : K) : Subfield Ω where
  carrier := {s | ∃ (t : ℕ) (g h : MRing ι), IsMultiHomog g (blockDeg k₀ t) ∧ IsMultiHomog h (blockDeg k₀ t) ∧
    aeval Y h ≠ 0 ∧ aeval Y g = s * aeval Y h}
  zero_mem' := ⟨0, 0, 1, homog_zero _, homog_one_block k₀, by simp, by simp⟩
  one_mem' := ⟨0, 1, 1, homog_one_block k₀, homog_one_block k₀, by simp, by simp⟩
  add_mem' := by
    rintro s s' ⟨t, g, h, hg, hh, hh0, he⟩ ⟨t', g', h', hg', hh', hh0', he'⟩
    refine ⟨t + t', g * h' + h * g', h * h', homog_add (homog_mul_block hg hh') (homog_mul_block hh hg'),
      homog_mul_block hh hh', by rw [map_mul]; exact mul_ne_zero hh0 hh0', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, he, he']
    ring
  neg_mem' := by
    rintro s ⟨t, g, h, hg, hh, hh0, he⟩
    exact ⟨t, -g, h, homog_neg hg, hh, hh0, by rw [map_neg, he, neg_mul]⟩
  mul_mem' := by
    rintro s s' ⟨t, g, h, hg, hh, hh0, he⟩ ⟨t', g', h', hg', hh', hh0', he'⟩
    refine ⟨t + t', g * g', h * h', homog_mul_block hg hg', homog_mul_block hh hh',
      by rw [map_mul]; exact mul_ne_zero hh0 hh0', ?_⟩
    rw [map_mul, map_mul, he, he']
    ring
  inv_mem' := by
    rintro s ⟨t, g, h, hg, hh, hh0, he⟩
    by_cases hs : s = 0
    · subst hs
      exact ⟨0, 0, 1, homog_zero _, homog_one_block k₀, by simp, by simp⟩
    · refine ⟨t, h, g, hh, hg, by rw [he]; exact mul_ne_zero hs hh0, ?_⟩
      rw [he, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
end Forms
end PowerHeightsirational
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


