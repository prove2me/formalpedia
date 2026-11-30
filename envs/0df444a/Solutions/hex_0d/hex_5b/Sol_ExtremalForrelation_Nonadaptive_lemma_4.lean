-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:49:59.614217+00:00
-- url     : https://prove2.me/submissions/b00cfeff-aba6-45df-bba9-9c7f8fcb4fbe

import Mathlib
import Definitions.hex_05.hex_70.Def_ExtremalForrelation_Nonadaptive_Pinning
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm

open Classical
namespace ExtremalForrelation.Nonadaptive.Lemma4Aux
open ExtremalForrelation.Nonadaptive

lemma minBin_mem {n : ℕ} (s : Finset (V n)) (hs : s.Nonempty) : minBin s ∈ s := by
  unfold minBin; rw [dif_pos hs]; exact (s.exists_min_image binVal hs).choose_spec.1

lemma rep_mk {n : ℕ} (W : Submodule (ZMod 2) (V n)) (c : V n ⧸ W) :
    Submodule.Quotient.mk (rep W c) = c := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W c
  have h := minBin_mem (Finset.univ.filter (fun y : V n => (Submodule.Quotient.mk y : V n ⧸ W) =
    Submodule.Quotient.mk x)) ⟨x, by simp⟩
  unfold rep
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  convert h

lemma dot_add_left {n : ℕ} (a b c : V n) : dot (a + b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (a b c : V n) : dot a (b + c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma sub_eq_add' {n : ℕ} (a b : V n) : a - b = a + b := by
  funext k; simp only [Pi.sub_apply, Pi.add_apply]
  generalize a k = x; generalize b k = y
  fin_cases x <;> fin_cases y <;> rfl

lemma orth_pair {n : ℕ} (K : Submodule (ZMod 2) (V n)) (u v : V n) (hu : u ∈ K)
    (hv : v ∈ orth K) : dot u v = 0 := hv u hu

end ExtremalForrelation.Nonadaptive.Lemma4Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Lemma4Aux in
theorem solution {n : ℕ} (hn : 4 ∣ n) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (π : (V n ⧸ K) ≃ (V n ⧸ orth K))
    (h : V n ⧸ K → ZMod 2) (s : ZMod 2) (x y : V n)
    (hxy : (Submodule.Quotient.mk y : V n ⧸ orth K) = π (Submodule.Quotient.mk x)) :
    gFun K π (hbarOf K π h s) y = fFun K π h x + dot x y + s := by
  unfold gFun hbarOf fFun
  rw [hxy, Equiv.symm_apply_apply]
  set φ := rep K (Submodule.Quotient.mk x) with hφ
  set ψ := rep (orth K) (π (Submodule.Quotient.mk x)) with hψ
  have h1 : x + φ ∈ K := by
    rw [← sub_eq_add']; rw [← Submodule.Quotient.eq]; rw [hφ, rep_mk]
  have h2 : ψ + y ∈ orth K := by
    rw [← sub_eq_add', ← Submodule.Quotient.eq, hψ, rep_mk, hxy]
  have key : dot (x + φ) (ψ + y) = 0 := orth_pair K _ _ h1 h2
  rw [dot_add_left, dot_add_right, dot_add_right] at key
  -- key : dot x ψ + dot x y + (dot φ ψ + dot φ y) = 0
  have e : dot φ y + dot φ ψ = dot x ψ + dot x y := by
    have : ∀ a b c d : ZMod 2, a + b + (c + d) = 0 → d + c = a + b := by decide
    exact this _ _ _ _ key
  calc dot φ y + (h (Submodule.Quotient.mk x) + dot φ ψ + s)
      = (dot φ y + dot φ ψ) + h (Submodule.Quotient.mk x) + s := by ring
    _ = (dot x ψ + dot x y) + h (Submodule.Quotient.mk x) + s := by rw [e]
    _ = dot x ψ + h (Submodule.Quotient.mk x) + dot x y + s := by ring
