-- Prove2me | solution 1 for CompositionAlgebra.finrank_eq_one_or_two_or_four_or_eight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:29:49.538285+00:00
-- url     : https://prove2.me/submissions/8623a046-a741-4414-ac3d-08c6aafe9bfb

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Theorems.hex_81.hex_2d.Thm_CompositionAlgebra_exists_unit_orthogonal
import Theorems.hex_ec.hex_a9.Thm_CompositionAlgebra_IsCompSubalgebra_isCompSubalgebra_double
import Theorems.hex_4f.hex_05.Thm_CompositionAlgebra_IsCompSubalgebra_forced_assoc
import Theorems.hex_b7.hex_b8.Thm_CompositionAlgebra_IsCompSubalgebra_finrank_double
import Theorems.hex_e8.hex_3e.Thm_CompositionAlgebra_IsCompSubalgebra_comm_of_assoc_double
import Theorems.hex_54.hex_9d.Thm_CompositionAlgebra_IsCompSubalgebra_le_span_one_of_comm_double
import Theorems.hex_bd.hex_05.Thm_CompositionAlgebra_isCompSubalgebra_spanOne

set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]
namespace CompositionAlgebra
theorem _root_.solution :
    Module.finrank ℝ C = 1 ∨ Module.finrank ℝ C = 2 ∨ Module.finrank ℝ C = 4 ∨
      Module.finrank ℝ C = 8 := by
  have hone : (1 : C) ≠ 0 := one_ne_zero
  set A0 : Submodule ℝ C := Submodule.span ℝ {(1 : C)} with hA0def
  have hA0 : IsCompSubalgebra A0 := isCompSubalgebra_spanOne
  have hr0 : Module.finrank ℝ A0 = 1 := finrank_span_singleton hone
  by_cases h0 : A0 = ⊤
  · left; rw [← finrank_top ℝ C, ← h0]; exact hr0
  obtain ⟨u1, hu1, hnu1⟩ := exists_unit_orthogonal h0
  set A1 : Submodule ℝ C := double A0 u1 with hA1def
  have hA1 : IsCompSubalgebra A1 := hA0.isCompSubalgebra_double hu1 hnu1
  have hr1 : Module.finrank ℝ A1 = 2 := by
    rw [hA1def, hA0.finrank_double hu1 hnu1, hr0]
  by_cases h1 : A1 = ⊤
  · right; left; rw [← finrank_top ℝ C, ← h1]; exact hr1
  obtain ⟨u2, hu2, hnu2⟩ := exists_unit_orthogonal h1
  set A2 : Submodule ℝ C := double A1 u2 with hA2def
  have hA2 : IsCompSubalgebra A2 := hA1.isCompSubalgebra_double hu2 hnu2
  have hr2 : Module.finrank ℝ A2 = 4 := by
    rw [hA2def, hA1.finrank_double hu2 hnu2, hr1]
  by_cases h2 : A2 = ⊤
  · right; right; left; rw [← finrank_top ℝ C, ← h2]; exact hr2
  obtain ⟨u3, hu3, hnu3⟩ := exists_unit_orthogonal h2
  set A3 : Submodule ℝ C := double A2 u3 with hA3def
  have hA3 : IsCompSubalgebra A3 := hA2.isCompSubalgebra_double hu3 hnu3
  have hr3 : Module.finrank ℝ A3 = 8 := by
    rw [hA3def, hA2.finrank_double hu3 hnu3, hr2]
  by_cases h3 : A3 = ⊤
  · right; right; right; rw [← finrank_top ℝ C, ← h3]; exact hr3
  -- A fourth doubling is impossible.
  exfalso
  obtain ⟨u4, hu4, hnu4⟩ := exists_unit_orthogonal h3
  have hassoc : ∀ x ∈ A3, ∀ y ∈ A3, ∀ z ∈ A3, (x * y) * z = x * (y * z) :=
    hA3.forced_assoc hu4 hnu4
  rw [hA3def] at hassoc
  have hcomm2 : ∀ x ∈ A2, ∀ y ∈ A2, x * y = y * x :=
    hA2.comm_of_assoc_double hu3 hnu3 hassoc
  rw [hA2def] at hcomm2
  have hle : A1 ≤ Submodule.span ℝ {(1 : C)} :=
    hA1.le_span_one_of_comm_double hu2 hnu2 hcomm2
  have hlt : Module.finrank ℝ A1 ≤ 1 := by
    have hm := Submodule.finrank_mono hle
    rwa [finrank_span_singleton hone] at hm
  omega
end CompositionAlgebra
