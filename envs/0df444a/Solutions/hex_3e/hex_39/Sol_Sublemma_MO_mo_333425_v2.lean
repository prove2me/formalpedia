-- Prove2me | solution 1 for Sublemma.MO.mo_333425_v2
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T21:00:01.295315+00:00
-- url     : https://prove2.me/submissions/c8e484c1-db6a-476d-b174-6c86ebc9389e

import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Definitions.hex_3d.hex_d6.Def_Sublemma_Defs_mo_333425

set_option autoImplicit false

open Sublemma.Defs.mo_333425

theorem solution :
    (∀ p : AngleCircle × AngleCircle, (flow 1 p).1 = p.1) ∧
    (∀ (p : AngleCircle × AngleCircle) (t : ℝ), 0 < t → flow t p ≠ p) := by
  constructor
  · intro p
    change p.1+((1:ℝ):AngleCircle) = p.1
    rw [AddCircle.coe_period,add_zero]
  · intro p t ht h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    change p.1+(t:AngleCircle) = p.1 at ha
    change p.2+((Real.sqrt 2*t:ℝ):AngleCircle) = p.2 at hb
    obtain ⟨a,ha'⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (add_eq_left.mp ha)
    obtain ⟨b,hb'⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (add_eq_left.mp hb)
    simp only [zsmul_eq_mul,mul_one] at ha' hb'
    have ha0 : a ≠ 0 := by intro hz; simp [hz] at ha'; linarith
    apply irrational_sqrt_two.ne_rational b a
    apply (eq_div_iff (by exact_mod_cast ha0)).2
    rw [ha']; exact hb'.symm
