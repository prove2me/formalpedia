-- Prove2me | solution 2 for NonAbelianSidonDichotomy.sp1_structure_theorems
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:01:17.702832+00:00
-- url     : https://prove2.me/submissions/8acc418d-1472-4edb-bb89-51eff54251da

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_13.hex_15.Thm_NonAbelianSidonDichotomy_mul_right_cancel

open NonAbelianSidonDichotomy

theorem solution {G : Type} [DecidableEq G] (Gops : GroupOps G)
    (hsp : ∀ x y : G, Gops.mul x y ≠ Gops.mul y x → Gops.mul x x = Gops.mul y y) :
    (∀ x y w u : G, Gops.mul x w ≠ Gops.mul w x → Gops.mul y u ≠ Gops.mul u y →
      Gops.mul x x = Gops.mul y y) ∧
    (∀ x w z : G, Gops.mul x w ≠ Gops.mul w x → IsCentral Gops z →
      Gops.mul z z = Gops.one) ∧
    (∀ x y : G, Gops.mul x y ≠ Gops.mul y x →
      IsCentral Gops (Gops.mul x x) ∧
      Gops.mul (Gops.mul x x) (Gops.mul x x) = Gops.one ∧
      Gops.mul x x ≠ Gops.one ∧
      Gops.mul y x = Gops.mul (Gops.mul x y) (Gops.mul x x)) := by
  have hStepA : ∀ x y w u : G, Gops.mul x w ≠ Gops.mul w x → Gops.mul y u ≠ Gops.mul u y →
      Gops.mul x x = Gops.mul y y := by
    intro x y w u hxw hyu
    by_cases hxy : Gops.mul x y = Gops.mul y x
    · by_cases hwy : Gops.mul w y = Gops.mul y w
      · by_cases hxu : Gops.mul x u = Gops.mul u x
        · have huwx : Gops.mul (Gops.mul u w) x ≠ Gops.mul x (Gops.mul u w) := by
            intro h
            have h1 : Gops.mul u (Gops.mul w x) = Gops.mul u (Gops.mul x w) := by
              calc Gops.mul u (Gops.mul w x)
                  = Gops.mul (Gops.mul u w) x := (Gops.mul_assoc u w x).symm
                _ = Gops.mul x (Gops.mul u w) := h
                _ = Gops.mul (Gops.mul x u) w := (Gops.mul_assoc x u w).symm
                _ = Gops.mul (Gops.mul u x) w := by rw [hxu]
                _ = Gops.mul u (Gops.mul x w) := Gops.mul_assoc u x w
            exact hxw (mul_left_cancel Gops h1).symm
          have huwy : Gops.mul (Gops.mul u w) y ≠ Gops.mul y (Gops.mul u w) := by
            intro h
            have h1 : Gops.mul (Gops.mul u y) w = Gops.mul (Gops.mul y u) w := by
              calc Gops.mul (Gops.mul u y) w
                  = Gops.mul u (Gops.mul y w) := Gops.mul_assoc u y w
                _ = Gops.mul u (Gops.mul w y) := by rw [hwy]
                _ = Gops.mul (Gops.mul u w) y := (Gops.mul_assoc u w y).symm
                _ = Gops.mul y (Gops.mul u w) := h
                _ = Gops.mul (Gops.mul y u) w := (Gops.mul_assoc y u w).symm
            exact hyu (mul_right_cancel Gops h1).symm
          exact Eq.trans (hsp x (Gops.mul u w) (fun h => huwx h.symm)) (hsp (Gops.mul u w) y huwy)
        · exact Eq.trans (hsp x u hxu) (hsp u y (fun h => hyu h.symm))
      · exact Eq.trans (hsp x w hxw) (hsp w y hwy)
    · exact hsp x y hxy
  have hStepB : ∀ x w z : G, Gops.mul x w ≠ Gops.mul w x → IsCentral Gops z →
      Gops.mul z z = Gops.one := by
    intro x w z hxw hz
    have hxzw : Gops.mul (Gops.mul x z) w ≠ Gops.mul w (Gops.mul x z) := by
      intro h
      have h1 : Gops.mul (Gops.mul x w) z = Gops.mul (Gops.mul w x) z := by
        calc Gops.mul (Gops.mul x w) z
            = Gops.mul x (Gops.mul w z) := Gops.mul_assoc x w z
          _ = Gops.mul x (Gops.mul z w) := by rw [hz w]
          _ = Gops.mul (Gops.mul x z) w := (Gops.mul_assoc x z w).symm
          _ = Gops.mul w (Gops.mul x z) := h
          _ = Gops.mul (Gops.mul w x) z := (Gops.mul_assoc w x z).symm
      exact hxw (mul_right_cancel Gops h1)
    have hsq1 : Gops.mul (Gops.mul x z) (Gops.mul x z) = Gops.mul w w := hsp (Gops.mul x z) w hxzw
    have hsq2 : Gops.mul x x = Gops.mul w w := hsp x w hxw
    have hsq3 : Gops.mul (Gops.mul x z) (Gops.mul x z) = Gops.mul (Gops.mul x x) (Gops.mul z z) := by
      calc Gops.mul (Gops.mul x z) (Gops.mul x z)
          = Gops.mul x (Gops.mul z (Gops.mul x z)) := Gops.mul_assoc x z (Gops.mul x z)
        _ = Gops.mul x (Gops.mul (Gops.mul z x) z) := by rw [← Gops.mul_assoc z x z]
        _ = Gops.mul x (Gops.mul (Gops.mul x z) z) := by rw [hz x]
        _ = Gops.mul x (Gops.mul x (Gops.mul z z)) := by rw [Gops.mul_assoc x z z]
        _ = Gops.mul (Gops.mul x x) (Gops.mul z z) := (Gops.mul_assoc x x (Gops.mul z z)).symm
    have heq : Gops.mul (Gops.mul x x) (Gops.mul z z) = Gops.mul (Gops.mul x x) Gops.one := by
      rw [← hsq3, hsq1, ← hsq2, Gops.mul_one]
    exact mul_left_cancel Gops heq
  refine ⟨hStepA, hStepB, ?_⟩
  intro x y hxy
  have hc_cent : IsCentral Gops (Gops.mul x x) := by
    intro g
    by_cases hcg : Gops.mul (Gops.mul x x) g = Gops.mul g (Gops.mul x x)
    · exact hcg
    · exfalso
      have hgc : Gops.mul g (Gops.mul x x) ≠ Gops.mul (Gops.mul x x) g := fun h => hcg h.symm
      have hg2 : Gops.mul x x = Gops.mul g g := hStepA x g y (Gops.mul x x) hxy hgc
      have hcomm : Gops.mul (Gops.mul x x) g = Gops.mul g (Gops.mul x x) := by
        rw [hg2, Gops.mul_assoc]
      exact hcg hcomm
  have hc2 : Gops.mul (Gops.mul x x) (Gops.mul x x) = Gops.one := hStepB x y (Gops.mul x x) hxy hc_cent
  have hxy_x : Gops.mul (Gops.mul x y) x ≠ Gops.mul x (Gops.mul x y) := by
    intro h
    rw [Gops.mul_assoc] at h
    exact hxy (mul_left_cancel Gops h).symm
  have hxy2 : Gops.mul (Gops.mul x y) (Gops.mul x y) = Gops.mul x x := hsp (Gops.mul x y) x hxy_x
  have hy2 : Gops.mul y y = Gops.mul x x := (hsp x y hxy).symm
  have hc_ne1 : Gops.mul x x ≠ Gops.one := by
    intro hc1
    have hx1 : Gops.mul x x = Gops.one := hc1
    have hy1 : Gops.mul y y = Gops.one := by rw [hy2, hc1]
    have hxy1 : Gops.mul (Gops.mul x y) (Gops.mul x y) = Gops.one := by rw [hxy2, hc1]
    have hcomm : Gops.mul x y = Gops.mul y x := by
      have s1 := congrArg (Gops.mul x) hxy1
      rw [Gops.mul_one] at s1
      have s2 := congrArg (fun t => Gops.mul t y) s1
      have lhs : Gops.mul (Gops.mul x (Gops.mul (Gops.mul x y) (Gops.mul x y))) y = Gops.mul y x := by
        calc Gops.mul (Gops.mul x (Gops.mul (Gops.mul x y) (Gops.mul x y))) y
            = Gops.mul (Gops.mul (Gops.mul x x) (Gops.mul y x)) (Gops.mul y y) := by
                simp only [Gops.mul_assoc]
          _ = Gops.mul y x := by rw [hx1, hy1, Gops.one_mul, Gops.mul_one]
      rw [lhs] at s2
      exact s2.symm
    exact hxy hcomm
  have hcomm_law : Gops.mul y x = Gops.mul (Gops.mul x y) (Gops.mul x x) := by
    have hlhs : Gops.mul (Gops.mul x (Gops.mul (Gops.mul x y) (Gops.mul x y))) y = Gops.mul y x := by
      calc Gops.mul (Gops.mul x (Gops.mul (Gops.mul x y) (Gops.mul x y))) y
          = Gops.mul (Gops.mul (Gops.mul x x) (Gops.mul y x)) (Gops.mul y y) := by
              simp only [Gops.mul_assoc]
        _ = Gops.mul (Gops.mul (Gops.mul x x) (Gops.mul y x)) (Gops.mul x x) := by rw [hy2]
        _ = Gops.mul (Gops.mul x x) (Gops.mul (Gops.mul y x) (Gops.mul x x)) := Gops.mul_assoc _ _ _
        _ = Gops.mul (Gops.mul x x) (Gops.mul (Gops.mul x x) (Gops.mul y x)) := by rw [hc_cent (Gops.mul y x)]
        _ = Gops.mul (Gops.mul (Gops.mul x x) (Gops.mul x x)) (Gops.mul y x) := (Gops.mul_assoc _ _ _).symm
        _ = Gops.mul Gops.one (Gops.mul y x) := by rw [hc2]
        _ = Gops.mul y x := Gops.one_mul _
    have hrhs : Gops.mul (Gops.mul x (Gops.mul x x)) y = Gops.mul (Gops.mul x y) (Gops.mul x x) := by
      calc Gops.mul (Gops.mul x (Gops.mul x x)) y
          = Gops.mul x (Gops.mul (Gops.mul x x) y) := Gops.mul_assoc _ _ _
        _ = Gops.mul x (Gops.mul y (Gops.mul x x)) := by rw [hc_cent y]
        _ = Gops.mul (Gops.mul x y) (Gops.mul x x) := (Gops.mul_assoc _ _ _).symm
    rw [← hlhs, hxy2, hrhs]
  exact ⟨hc_cent, hc2, hc_ne1, hcomm_law⟩
