-- Prove2me | solution 1 for P07ShearNormalizationPreservesEffectiveEight
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T17:19:05.501798+00:00
-- url     : https://prove2.me/submissions/9211241c-dcbe-44b3-a3b9-2125edf4312c

import Theorems.hex_ef.hex_c8.Thm_P07ContractionShearAB01
import Theorems.hex_15.hex_7f.Thm_P07ContractionShearAB23
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace P07FourForm.Normalize

theorem contraction_shear_AB (g : Support → Field) (x : Fin 8 → Field)
    (s : Support) (a b : Fin 8) (ha : a ∈ A) (hb : b ∉ A) (c : Field) :
    contractionCoeffs (shear g a b c) x s =
      shear (contractionCoeffs g (vectorShear x a b c)) a b c s := by
  fin_cases a
  · exact P07ContractionShearAB01 g x s 0 b c (Or.inl rfl) hb
  · exact P07ContractionShearAB01 g x s 1 b c (Or.inr rfl) hb
  · exact P07ContractionShearAB23 g x s 2 b c (Or.inl rfl) hb
  · exact P07ContractionShearAB23 g x s 3 b c (Or.inr rfl) hb
  · simp [A] at ha
  · simp [A] at ha
  · simp [A] at ha
  · simp [A] at ha

theorem vector_shear_involutive (x : Fin 8 → Field) (a b : Fin 8)
    (c : Field) (hab : a ≠ b) :
    vectorShear (vectorShear x a b c) a b c = x := by
  have htwo (z : Field) : z + z = 0 := by
    rw [← two_mul]
    have h : (2 : Field) = 0 := by decide
    rw [h, zero_mul]
  funext i
  by_cases hi : i = a
  · subst i
    simp [vectorShear, hab.symm, add_assoc, htwo]
  · simp [vectorShear, hi]

private theorem unshear_cubics (f h : Support → Field) (a b : Fin 8) (c : Field)
    (heq : ∀ s : Support, s.card = 3 → shear f a b c s = shear h a b c s) :
    ∀ s : Support, s.card = 3 → f s = h s := by
  intro s hs
  by_cases habs : b ∈ s ∧ a ∉ s
  · let t := insert a (s.erase b)
    have htcard : t.card = 3 := by
      simp [t, habs.1, habs.2, hs]
    have ht : f t = h t := by
      have hh := heq t htcard
      simpa [shear, t] using hh
    have hh := heq s hs
    simp only [shear, if_pos habs] at hh
    change f s + c * f t = h s + c * h t at hh
    rw [ht] at hh
    exact add_right_cancel hh
  · have hh := heq s hs
    simpa [shear, habs] using hh

theorem effective_shear_AB (g : Support → Field) (a b : Fin 8)
    (ha : a ∈ A) (hb : b ∉ A) (c : Field)
    (heff : Module.finrank Field (LinearMap.range (contractionLinear g)) = 8) :
    Module.finrank Field (LinearMap.range (contractionLinear (shear g a b c))) = 8 := by
  have hab : a ≠ b := by intro h; subst b; exact hb ha
  have hdim := (contractionLinear g).finrank_range_add_finrank_ker
  have hsource : Module.finrank Field (Fin 8 → Field) = 8 := by simp
  rw [heff, hsource] at hdim
  have hker : Module.finrank Field (LinearMap.ker (contractionLinear g)) = 0 := by
    have hh : 8 + Module.finrank Field (LinearMap.ker (contractionLinear g)) = 8 := by
      simpa using hdim
    omega
  have hinj : Function.Injective (contractionLinear g) :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
  have hnew : Function.Injective (contractionLinear (shear g a b c)) := by
    intro x y hxy
    have hC : ∀ s : Support, s.card = 3 →
        shear (contractionCoeffs g (vectorShear x a b c)) a b c s =
        shear (contractionCoeffs g (vectorShear y a b c)) a b c s := by
      intro s hs
      have hh := congrFun hxy ⟨s, hs⟩
      change contractionCoeffs (shear g a b c) x s =
        contractionCoeffs (shear g a b c) y s at hh
      simpa only [contraction_shear_AB g x s a b ha hb c,
        contraction_shear_AB g y s a b ha hb c] using hh
    have hV : vectorShear x a b c = vectorShear y a b c := by
      apply hinj
      funext s
      exact unshear_cubics _ _ a b c hC s.1 s.2
    have hh := congrArg (fun z => vectorShear z a b c) hV
    simpa only [vector_shear_involutive _ a b c hab] using hh
  rw [LinearMap.finrank_range_of_inj hnew]
  exact hsource

private theorem effective_fold (coeff : Fin 8 → Fin 8 → Field)
    (ps : List (Fin 8 × Fin 8)) (g : Support → Field)
    (hvalid : ∀ p ∈ ps, p.1 ∈ A ∧ p.2 ∉ A)
    (heff : Module.finrank Field (LinearMap.range (contractionLinear g)) = 8) :
    Module.finrank Field
      (LinearMap.range (contractionLinear
        (ps.foldl (fun h p => shear h p.1 p.2 (coeff p.1 p.2)) g))) = 8 := by
  induction ps generalizing g with
  | nil => exact heff
  | cons p ps ih =>
    simp only [List.foldl_cons]
    apply ih
    · intro q hq
      exact hvalid q (by simp [hq])
    · have hp := hvalid p (by simp)
      exact effective_shear_AB g p.1 p.2 hp.1 hp.2 (coeff p.1 p.2) heff

private theorem steps_valid : ∀ p ∈ steps, p.1 ∈ A ∧ p.2 ∉ A := by decide

theorem normalization_preserves_effective (g : Support → Field)
    (heff : Module.finrank Field (LinearMap.range (contractionLinear g)) = 8) :
    Module.finrank Field (LinearMap.range (contractionLinear (normalize g))) = 8 := by
  exact effective_fold (fun a b => g (insert b (A.erase a))) steps g steps_valid heff

end P07FourForm.Normalize

theorem solution : ∀ g : P07FourForm.Normalize.Support → ZMod 2,
    Module.finrank (ZMod 2) (LinearMap.range (P07FourForm.contractionLinear g)) = 8 →
    Module.finrank (ZMod 2) (LinearMap.range
      (P07FourForm.contractionLinear (P07FourForm.Normalize.normalize g))) = 8 := by
  exact P07FourForm.Normalize.normalization_preserves_effective

#print axioms solution
