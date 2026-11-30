-- Prove2me | Definitions.hex_fa.hex_97.Def_Polychromatic_FourThree_FourThree
-- name    : Polychromatic_FourThree_FourThree
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T08:53:47.648398+00:00
-- url     : https://prove2.me/theorems/fa974208-3af9-40ed-8edf-f44be047b19f
-- title:
--   Four Three
-- statement:
--   Definitions and structural lemmas for Four Three, from Bhavik Mehta's pinned Polychromatic colourings of integers development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/FourThree.lean

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.Submodule
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Definitions.hex_25.hex_32.Def_Polychromatic_PolychromNumber
import Definitions.hex_9d.hex_ae.Def_Polychromatic_FourThree_Theory
import Theorems.hex_13.hex_19.Thm_P2M_allB_succ__7fe096bf361f
import Theorems.hex_e4.hex_9b.Thm_accept_of_three
import Theorems.hex_99.hex_59.Thm_allA_one
import Theorems.hex_15.hex_82.Thm_allA_succ_of_accept
import Theorems.hex_10.hex_6e.Thm_allA_succ_of_gcd
import Theorems.hex_7c.hex_a6.Thm_allA_zero
import Theorems.hex_b9.hex_4b.Thm_allB_one
import Theorems.hex_00.hex_58.Thm_allB_succ
import Theorems.hex_06.hex_a5.Thm_allB_two
import Theorems.hex_8f.hex_ef.Thm_allB_zero
import Theorems.hex_f2.hex_54.Thm_allC_one
import Theorems.hex_1c.hex_57.Thm_allC_succ
import Theorems.hex_1a.hex_e7.Thm_allC_three
import Theorems.hex_2d.hex_fc.Thm_allC_two
import Theorems.hex_4c.hex_f4.Thm_allC_zero
import Theorems.hex_0d.hex_b6.Thm_hasPolychromColouring_neg
import Theorems.hex_1d.hex_66.Thm_hasPolychromColouring_univ
import Theorems.hex_1e.hex_b0.Thm_polychromNumber_pair
import Theorems.hex_91.hex_5e.Thm_polychromNumber_singleton
import Theorems.hex_ac.hex_59.Thm_polychromNumber_univ
attribute [local simp] hasPolychromColouring_neg
attribute [local simp] hasPolychromColouring_univ
attribute [local simp] polychromNumber_pair
attribute [local simp] polychromNumber_singleton
attribute [local simp] polychromNumber_univ


set_option autoImplicit true
open Finset
lemma accept_3_0 (a b c : ℕ)
    (hb : (b.mod (nat_lit 3)).beq (nat_lit 1)) (hc : (c.mod (nat_lit 3)).beq (nat_lit 2)) :
    Accept a b c :=
  accept_of_three (by simp [helper hb, helper hc])
lemma accept_3_1 (a b c : ℕ)
    (hb : (b.mod (nat_lit 3)).beq (nat_lit 2)) (hc : (c.mod (nat_lit 3)).beq (nat_lit 1)) :
    Accept a b c :=
  accept_of_three (by simp [helper hb, helper hc, Finset.insert_subset_iff])
lemma accept_3_2 (a b c : ℕ)
    (ha : (a.mod (nat_lit 3)).beq (nat_lit 1)) (hc : (c.mod (nat_lit 3)).beq (nat_lit 2)) :
    Accept a b c :=
  accept_of_three (by simp [helper ha, helper hc, Finset.insert_subset_iff])
lemma accept_3_3 (a b c : ℕ)
    (ha : (a.mod (nat_lit 3)).beq (nat_lit 2)) (hc : (c.mod (nat_lit 3)).beq (nat_lit 1)) :
    Accept a b c :=
  accept_of_three (by simp [helper ha, helper hc, Finset.insert_subset_iff])
lemma accept_3_4 (a b c : ℕ)
    (ha : (a.mod (nat_lit 3)).beq (nat_lit 1)) (hb : (b.mod (nat_lit 3)).beq (nat_lit 2)) :
    Accept a b c :=
  accept_of_three (by simp [helper ha, helper hb, Finset.insert_subset_iff])
lemma accept_3_5 (a b c : ℕ)
    (ha : (a.mod (nat_lit 3)).beq (nat_lit 2)) (hb : (b.mod (nat_lit 3)).beq (nat_lit 1)) :
    Accept a b c :=
  accept_of_three (by simp [helper ha, helper hb, Finset.insert_subset_iff])
lemma allA_of_3_0 (A b c : ℕ)
    (hb : (b.mod (nat_lit 3)).beq (nat_lit 1)) (hc : (c.mod (nat_lit 3)).beq (nat_lit 2)) :
    allA A b c := by
  intro a _ _ _ _ _
  apply accept_3_0 a b c hb hc
lemma allA_of_3_1 (A b c : ℕ)
    (hb : (b.mod (nat_lit 3)).beq (nat_lit 2)) (hc : (c.mod (nat_lit 3)).beq (nat_lit 1)) :
    allA A b c := by
  intro a _ _ _ _ _
  apply accept_3_1 a b c hb hc
def mkColourVector (l : Array (Fin 3)) (x : Fin 3) : Nat :=
  l.foldr (init := 0) fun k i ↦ Nat.bit (k == x) i


