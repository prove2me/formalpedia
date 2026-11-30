-- Prove2me | solution 1 for ioc_not_open
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:21:29.537196+00:00
-- url     : https://prove2.me/submissions/ebe5c386-c131-4a45-9460-94606431f140

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval

set_option autoImplicit true
open Function
open Set
theorem _root_.solution (x y : Real) (hxy : x < y) : ¬ IsOpen (Ioc x y) := by
  have hu : (Ioc x y) ∪ (Iio y) = (Iic y)
  ext p
  simp only [mem_union, mem_Ioc, mem_Iio, mem_Iic]
  apply Iff.intro
  intro h
  rcases h with (h1|h2)
  tauto
  exact le_of_lt h2
  by_cases hp : p = y
  intro h
  rw [hp]
  simp only [le_refl, and_true, lt_self_iff_false, or_false]
  exact hxy
  intro h
  right
  exact lt_of_le_of_ne h hp

  by_contra hopen
  have hopen' : IsOpen (Iio y) := isOpen_Iio
  have hopen'' : IsOpen (Iic y)
  rw [←hu]
  exact IsOpen.union hopen hopen'

  have hc : IsOpen ((Iic y)ᶜ)
  simp only [compl_Iic]
  exact isOpen_Ioi

  have hcon := isPreconnected_univ (Iic y) ((Iic y)ᶜ) hopen'' hc
               (by simp only [compl_Iic, Iic_union_Ioi, subset_refl])
               (by simp only [univ_inter, nonempty_Iic])
               (by simp only [compl_Iic, univ_inter, nonempty_Ioi])
  simp only [compl_Iic, univ_inter] at hcon
  rcases hcon with ⟨x,hx⟩
  simp at hx
  linarith
