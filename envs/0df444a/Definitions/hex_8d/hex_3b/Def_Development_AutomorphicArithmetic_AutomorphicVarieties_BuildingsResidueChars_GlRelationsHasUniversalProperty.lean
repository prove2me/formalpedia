-- Prove2me | Definitions.hex_8d.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GlRelationsHasUniversalProperty
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GlRelationsHasUniversalProperty
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:27.398475+00:00
-- url     : https://prove2.me/theorems/8d3bf3fd-893e-5caa-982c-f68845986b25
-- title:
--   Gl Relations Has Universal Property
-- statement:
--   Definitions and structural lemmas for Gl Relations Has Universal Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/GlRelationsHasUniversalProperty.lean

import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
import Definitions.hex_cf.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CenterEnvelopingGLLeAdjoinQuantumDet
import Theorems.hex_63.hex_ba.Thm_GroundTheory_Automorphic_HarishChandra_E_mul_sub_mul__63bac1
import Theorems.hex_80.hex_af.Thm_GroundTheory_Automorphic_HarishChandra_canon_zero
import Theorems.hex_42.hex_0c.Thm_GroundTheory_Automorphic_HarishChandra_diagExp_apply
import Theorems.hex_a7.hex_ff.Thm_GroundTheory_Automorphic_HarishChandra_eq_sum_E
import Theorems.hex_90.hex_86.Thm_GroundTheory_Automorphic_HarishChandra_expand_zero
import Theorems.hex_24.hex_2e.Thm_GroundTheory_Automorphic_HarishChandra_fischer_zero_left
import Theorems.hex_4f.hex_4f.Thm_GroundTheory_Automorphic_HarishChandra_fischer_zero_right
import Theorems.hex_08.hex_45.Thm_GroundTheory_Automorphic_HarishChandra_harishChandraEquiv_apply
import Theorems.hex_1c.hex_4b.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_X
import Theorems.hex_56.hex_36.Thm_GroundTheory_Automorphic_HarishChandra_hcProj0_apply
import Theorems.hex_5c.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_cons
import Theorems.hex_e4.hex_c7.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_nil
import Theorems.hex_eb.hex_ae.Thm_GroundTheory_Automorphic_HarishChandra_pbw_apply
import Theorems.hex_55.hex_96.Thm_GroundTheory_Automorphic_HarishChandra_word_append
import Theorems.hex_b2.hex_31.Thm_GroundTheory_Automorphic_HarishChandra_word_cons
import Theorems.hex_20.hex_57.Thm_GroundTheory_Automorphic_HarishChandra_word_nil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HarishChandra.canon_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.diagExp_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.expand_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.fischer_zero_left
attribute [local simp] GroundTheory.Automorphic.HarishChandra.fischer_zero_right
attribute [local simp] GroundTheory.Automorphic.HarishChandra.harishChandraEquiv_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcEmb_X
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcProj0_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_nil
attribute [local simp] GroundTheory.Automorphic.HarishChandra.pbw_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_append
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_nil


set_option autoImplicit false
open GroundTheory.Automorphic.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
namespace UpperTheory.V.Af.CuspFin.One
noncomputable def lin {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (F : Fin n → Fin n → A) :
    gl n →ₗ[ℂ] A where
  toFun X := ∑ a : Fin n × Fin n, X a.1 a.2 • F a.1 a.2
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum, mul_smul]
theorem lin_E {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (F : Fin n → Fin n → A) (a : Fin n × Fin n) :
    lin F (E a) = F a.1 a.2 := by
  obtain ⟨i, j⟩ := a
  show ∑ b : Fin n × Fin n, (E (i, j)) b.1 b.2 • F b.1 b.2 = F i j
  rw [Finset.sum_eq_single (i, j)]
  · simp [E]
  · rintro ⟨k, l⟩ _ hb
    have : ¬ (i = k ∧ j = l) := fun h => hb (by rw [h.1, h.2])
    simp [E, Matrix.single_apply, this]
  · simp
theorem lin_lie {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (F : Fin n → Fin n → A)
    (hF : Formalism.REAL.GlRel F) (X Y : gl n) : lin F ⁅X, Y⁆ = ⁅lin F X, lin F Y⁆ := by
  have hE : ∀ a b : Fin n × Fin n, lin F ⁅E a, E b⁆ = ⁅lin F (E a), lin F (E b)⁆ := by
    intro a b
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, E_mul_sub_mul, lin_E, lin_E,
      hF, map_sub]
    congr 1 <;> split_ifs <;> simp_all [lin_E]
  rw [eq_sum_E X, eq_sum_E Y]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, hE]
noncomputable def lie {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (F : Fin n → Fin n → A)
    (hF : Formalism.REAL.GlRel F) : gl n →ₗ⁅ℂ⁆ A :=
  { lin F with map_lie' := fun {X Y} => lin_lie F hF X Y }
end UpperTheory.V.Af.CuspFin.One


