-- Prove2me | Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:39.668613+00:00
-- url     : https://prove2.me/theorems/444f2a4c-e79e-54da-b078-cfc5e17fcfa0
-- title:
--   PSection Lattice Finite
-- statement:
--   Definitions and structural lemmas for PSection Lattice Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionLatticeFinite.lean

import Mathlib
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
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
namespace SectionLatticeFinite
section Groups
variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
end Groups
section Homog
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]
theorem homog_mul {f g : MRing ι} {a b : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g b) :
    IsMultiHomog (f * g) (a + b) := by
  classical
  intro m hm k
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, Pi.add_apply, hf m1 hm1 k, hg m2 hm2 k]
theorem homog_add {f g : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f + g) a := by
  classical
  intro m hm k
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hf m h k
  · exact hg m h k
theorem homog_neg {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) : IsMultiHomog (-f) a := by
  intro m hm k
  rw [MvPolynomial.support_neg] at hm
  exact hf m hm k
theorem homog_one : IsMultiHomog (1 : MRing ι) 0 := by
  classical
  intro m hm k
  rw [MvPolynomial.support_one, Finset.mem_singleton] at hm
  subst hm
  simp
theorem homog_zero (a : K → ℕ) : IsMultiHomog (0 : MRing ι) a := by
  intro m hm
  simp at hm
open Classical in
theorem homog_X (p : Σ k, ι k) : IsMultiHomog (X p : MRing ι) (Pi.single p.1 1) := by
  intro m hm k
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  obtain ⟨k0, i0⟩ := p
  by_cases h : k = k0
  · subst h
    simp [Finsupp.single_apply]
  · have : ∀ j : ι k, (⟨k0, i0⟩ : Σ k, ι k) ≠ ⟨k, j⟩ := fun j e => h (congrArg Sigma.fst e).symm
    simp [h]
end Homog
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
def fnField (y : (Σ k, ι k) → Ω) : Subfield Ω where
  carrier := {s | ∃ (d : K → ℕ) (g h : MRing ι), IsMultiHomog g d ∧ IsMultiHomog h d ∧
    aeval y h ≠ 0 ∧ aeval y g = s * aeval y h}
  mul_mem' := by
    rintro s t ⟨d, g, h, hg, hh, hh0, hgs⟩ ⟨e, g', h', hg', hh', hh0', hgt⟩
    exact ⟨d + e, g * g', h * h', homog_mul hg hg', homog_mul hh hh',
      by rw [map_mul]; exact mul_ne_zero hh0 hh0', by rw [map_mul, map_mul, hgs, hgt]; ring⟩
  one_mem' := ⟨0, 1, 1, homog_one, homog_one, by simp, by simp⟩
  add_mem' := by
    rintro s t ⟨d, g, h, hg, hh, hh0, hgs⟩ ⟨e, g', h', hg', hh', hh0', hgt⟩
    refine ⟨d + e, g * h' + h * g', h * h', homog_add (homog_mul hg hh') (homog_mul hh hg'),
      homog_mul hh hh', by rw [map_mul]; exact mul_ne_zero hh0 hh0', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, hgs, hgt]
    ring
  zero_mem' := ⟨0, 0, 1, homog_zero 0, homog_one, by simp, by simp⟩
  neg_mem' := by
    rintro s ⟨d, g, h, hg, hh, hh0, hgs⟩
    exact ⟨d, -g, h, homog_neg hg, hh, hh0, by rw [map_neg, hgs]; ring⟩
  inv_mem' := by
    rintro s ⟨d, g, h, hg, hh, hh0, hgs⟩
    by_cases hs : s = 0
    · subst hs
      rw [inv_zero]
      exact ⟨0, 0, 1, homog_zero 0, homog_one, by simp, by simp⟩
    · refine ⟨d, h, g, hh, hg, ?_, ?_⟩
      · rw [hgs]
        exact mul_ne_zero hs hh0
      · rw [hgs, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
omit [Fintype K] in
open Classical in

theorem ratio_mem (y : (Σ k, ι k) → Ω) (p : Σ k, ι k) (q : ι p.1) (hq : y ⟨p.1, q⟩ ≠ 0) :
    y p / y ⟨p.1, q⟩ ∈ fnField y :=
  ⟨Pi.single p.1 1, X p, X ⟨p.1, q⟩, homog_X p, homog_X ⟨p.1, q⟩, by rw [aeval_X]; exact hq,
    by rw [aeval_X, aeval_X, div_mul_cancel₀ _ hq]⟩
def yr (y : (Σ k, ι k) → Ω) (c0 : ∀ k, ι k) (hc0 : ∀ k, y ⟨k, c0 k⟩ ≠ 0) : (Σ k, ι k) → fnField y :=
  fun p => ⟨y p / y ⟨p.1, c0 p.1⟩, ratio_mem y p (c0 p.1) (hc0 p.1)⟩
section Rescaled
variable (y : (Σ k, ι k) → Ω) (c0 : ∀ k, ι k) (hc0 : ∀ k, y ⟨k, c0 k⟩ ≠ 0)
end Rescaled
end SectionLatticeFinite
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


