-- Prove2me | Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
-- name    : FourCubesMinimum_FourCubes_MinimumQuadraticDescent
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T20:26:56.650915+00:00
-- url     : https://prove2.me/theorems/1523b215-6370-5334-9385-f1da44891a63
-- title:
--   Quadratic coefficient subfield and coordinate membership
-- statement:
--   Let j:R→F be a field embedding and ω outside its image satisfy ω²+ω+1=0. For a subfield S of R, defines the subfield of F formed by j(a)+j(b)ω with a,b in S. The accompanying coordinate uniqueness and membership lemmas identify membership with membership of both coefficients in S.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumQuadraticDescent.lean

import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false


namespace FourCubes.Minimum

/-- Coefficients in the basis 1, ω are unique when ω is outside the
embedded coefficient field. -/
theorem quadratic_coordinates_unique {R F : Type*} [Field R] [Field F]
    (j : R →+* F) {ω : F} (hω : ω ∉ Set.range j)
    {a b c d : R} (h : j a + j b*ω = j c + j d*ω) : a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hn
    have hden : j (b-d) ≠ 0 := (map_ne_zero_iff j j.injective).mpr (sub_ne_zero.mpr hn)
    apply hω
    refine ⟨(c-a)/(b-d), ?_⟩
    rw [map_div₀]
    apply (div_eq_iff hden).mpr
    simp only [map_sub]
    linear_combination -h
  subst d
  exact ⟨j.injective (add_right_cancel h), rfl⟩

/-- Extend a subfield by the two basis elements 1 and ω, where ω is an
Eisenstein root outside the embedded field. The description by
coordinates will be used to descend field membership. -/
def quadraticCoefficientSubfield {R F : Type*} [Field R] [Field F]
    (j : R →+* F) (ω : F) (hω : ω^2 + ω + 1 = 0) (hout : ω ∉ Set.range j)
    (S : Subfield R) : Subfield F where
  carrier := {x | ∃ a ∈ S, ∃ b ∈ S, x = j a + j b*ω}
  zero_mem' := ⟨0,S.zero_mem,0,S.zero_mem,by simp⟩
  one_mem' := ⟨1,S.one_mem,0,S.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    refine ⟨a+c,S.add_mem ha hc,b+d,S.add_mem hb hd,?_⟩
    simp only [map_add]
    ring
  neg_mem' := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    refine ⟨-a,S.neg_mem ha,-b,S.neg_mem hb,?_⟩
    simp only [map_neg]
    ring
  mul_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    refine ⟨a*c-b*d,S.sub_mem (S.mul_mem ha hc) (S.mul_mem hb hd),
      a*d+b*c-b*d,S.sub_mem (S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc))
        (S.mul_mem hb hd),?_⟩
    simp only [map_add, map_sub, map_mul]
    linear_combination (j b*j d)*hω
  inv_mem' := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    let x := j a+j b*ω
    change ∃ c ∈ S, ∃ d ∈ S, x⁻¹ = j c+j d*ω
    by_cases hx : x = 0
    · refine ⟨0,S.zero_mem,0,S.zero_mem,?_⟩
      simp [hx]
    let n := a*a-a*b+b*b
    have hnS : n ∈ S := S.add_mem (S.sub_mem (S.mul_mem ha ha) (S.mul_mem ha hb)) (S.mul_mem hb hb)
    have hprod : x*(j (a-b)+j (-b)*ω) = j n := by
      simp only [x,n,map_add,map_sub,map_mul,map_neg]
      linear_combination -(j b)^2*hω
    have hn : n ≠ 0 := by
      intro hzero
      have hconj : j (a-b)+j (-b)*ω = 0 := by
        rw [hzero, map_zero] at hprod
        exact (mul_eq_zero.mp hprod).resolve_left hx
      have hh := quadratic_coordinates_unique j hout (hconj.trans (by simp : (0 : F) = j 0+j 0*ω))
      have hb0 : b = 0 := neg_eq_zero.mp hh.2
      have ha0 : a = 0 := by simpa only [hb0, sub_zero] using hh.1
      exact hx (by simp [x,ha0,hb0])
    have hnj : j n ≠ 0 := (map_ne_zero_iff j j.injective).mpr hn
    refine ⟨(a-b)/n,S.div_mem (S.sub_mem ha hb) hnS,-b/n,S.div_mem (S.neg_mem hb) hnS,?_⟩
    apply mul_left_cancel₀ hx
    rw [mul_inv_cancel₀ hx]
    symm
    simp only [map_div₀]
    calc
      _ = (x*(j (a-b)+j (-b)*ω))/j n := by ring
      _ = 1 := by rw [hprod,div_self hnj]

theorem mem_quadratic_coefficient_subfield {R F : Type*} [Field R] [Field F]
    (j : R →+* F) (ω : F) (hω : ω^2 + ω + 1 = 0) (hout : ω ∉ Set.range j)
    (S : Subfield R) (a b : R) :
    j a+j b*ω ∈ quadraticCoefficientSubfield j ω hω hout S ↔ a ∈ S ∧ b ∈ S := by
  constructor
  · rintro ⟨c,hc,d,hd,h⟩
    obtain ⟨rfl,rfl⟩ := quadratic_coordinates_unique j hout h
    exact ⟨hc,hd⟩
  · rintro ⟨ha,hb⟩
    exact ⟨a,ha,b,hb,rfl⟩

end FourCubes.Minimum


