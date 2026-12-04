-- Prove2me | solution 1 for GroundTheory.Automorphic.HarishChandra.rename_swap_harishChandraHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:19:15.235683+00:00
-- url     : https://prove2.me/submissions/5cbbf5b2-b28e-431a-aca1-fbb359507732

import Mathlib
import Definitions.hex_0f.hex_cd.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Projection
import Definitions.hex_c7.hex_b4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_VermaCoordEqZeroOfMemNPlusU
import Theorems.hex_44.hex_72.Thm_GroundTheory_Automorphic_HarishChandra_rootAt_lower_self
import Theorems.hex_cf.hex_05.Thm_GroundTheory_Automorphic_HarishChandra_rootAt_lower_other
import Theorems.hex_e2.hex_8d.Thm_GroundTheory_Automorphic_HarishChandra_rootAt_lower_of_ne
import Theorems.hex_f4.hex_be.Thm_GroundTheory_Automorphic_HarishChandra_eval_eq_eval_reflect
import Theorems.hex_80.hex_af.Thm_GroundTheory_Automorphic_HarishChandra_canon_zero
import Theorems.hex_42.hex_0c.Thm_GroundTheory_Automorphic_HarishChandra_diagExp_apply
import Theorems.hex_cd.hex_a2.Thm_GroundTheory_Automorphic_HarishChandra_eval_harishChandraHom
import Theorems.hex_90.hex_86.Thm_GroundTheory_Automorphic_HarishChandra_expand_zero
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
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcEmb_X
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcProj0_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_nil
attribute [local simp] GroundTheory.Automorphic.HarishChandra.pbw_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_append
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_nil



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
open MvPolynomial
variable {n : ℕ}
namespace GroundTheory.Automorphic.HarishChandra
theorem _root_.solution {i j : Fin n} (hij : (j : ℕ) = i + 1)
    (z : Subalgebra.center ℂ (U n)) :
    rename (Equiv.swap i j) (harishChandraHom z) = harishChandraHom z := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hrho : rhoVec n i - rhoVec n j = 1 := by
    have : (j : ℂ) = (i : ℂ) + 1 := by exact_mod_cast hij
    simp only [rhoVec, this]; ring
  refine MvPolynomial.funext fun mu => ?_
  rw [eval_rename, eval_harishChandraHom, eval_harishChandraHom,
    eval_eq_eval_reflect hij z.2 (mu - rhoVec n)]
  have hv : mu ∘ ⇑(Equiv.swap i j) - rhoVec n = (mu - rhoVec n) + fun k =>
      ((mu - rhoVec n) i - (mu - rhoVec n) j + 1) * ((rootAt (j, i) k : ℤ) : ℂ) := by
    funext k
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
    by_cases hki : k = i
    · subst hki
      rw [Equiv.swap_apply_left, rootAt_lower_self hne]
      push_cast
      linear_combination (-1 : ℂ) * hrho
    · by_cases hkj : k = j
      · subst hkj
        rw [Equiv.swap_apply_right, rootAt_lower_other hne]
        push_cast
        linear_combination hrho
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, rootAt_lower_of_ne hki hkj]
        push_cast; ring
  rw [hv]
end GroundTheory.Automorphic.HarishChandra
