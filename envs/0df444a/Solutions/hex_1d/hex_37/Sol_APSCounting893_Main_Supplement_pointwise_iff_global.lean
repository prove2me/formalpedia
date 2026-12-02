-- Prove2me | solution 1 for APSCounting893.Main.Supplement.pointwise_iff_global
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:04:19.378606+00:00
-- url     : https://prove2.me/submissions/59568f3b-058c-4e0b-9eb1-85a5128b6ef3

import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Rename
import Definitions.hex_cc.hex_01.Def_APSCounting893_Main_Supplement_Certificates

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement

theorem Dev_certificateAt_eq (m : ℕ) (c : Affine ℂ m) (Q : Certificate ℂ m) :
    certificateAt c Q = MvPolynomial.eval c (certificateSlice Q) := by
  have h : (MvPolynomial.eval (Sum.elim c (fun _ : Fin 2 => (0:ℂ)))) =
      (MvPolynomial.eval c).comp (certificateSlice (K := ℂ) (m := m)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [certificateSlice]
    · intro i; rcases i with i | i <;> simp [certificateSlice]
  have := congrArg (fun g => g Q) h
  simpa [certificateAt] using this

theorem chk_pointwise_iff_global (n m : ℕ) (F : PolynomialMap ℂ n m)
    (f : Polynomials ℂ n) :
    (∀ c : Affine ℂ m, ∃ Q : Certificate ℂ m,
      certificateAnnihilates F f Q ∧ certificateAt c Q = 1) ↔
    (∃ Q : Certificate ℂ m, certificateAnnihilates F f Q ∧ certificateSlice Q = 1) := by
  constructor
  · intro h
    let Iq : Ideal (Certificate ℂ m) := Ideal.comap
      (MvPolynomial.rename (R := ℂ) (Sum.elim (fun i : Fin m => i.castAdd 2)
        (fun j : Fin 2 => j.natAdd m))) (annihilator (phiSystem F f))
    let S : Ideal (Polynomials ℂ m) := Ideal.map (certificateSlice (K := ℂ) (m := m)) Iq
    have hz : MvPolynomial.zeroLocus ℂ S = ∅ := by
      ext c
      simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_empty_iff_false, iff_false]
      intro hc
      obtain ⟨Q, hQ, hQc⟩ := h c
      have h1 : certificateSlice Q ∈ S := Ideal.mem_map_of_mem _ (show Q ∈ Iq from hQ)
      have := hc _ h1
      rw [show (MvPolynomial.aeval c) (certificateSlice Q) =
        MvPolynomial.eval c (certificateSlice Q) from rfl, ← Dev_certificateAt_eq, hQc] at this
      exact one_ne_zero this
    have hrad : S.radical = ⊤ := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hz]
      ext p; simp [MvPolynomial.mem_vanishingIdeal_iff]
    have hS : S = ⊤ := Ideal.radical_eq_top.mp hrad
    have h1 : (1 : Polynomials ℂ m) ∈ S := hS ▸ Submodule.mem_top
    have hsurj : Function.Surjective (certificateSlice (K := ℂ) (m := m)) := by
      intro p
      refine ⟨MvPolynomial.rename Sum.inl p, ?_⟩
      simp only [certificateSlice, MvPolynomial.coe_eval₂Hom]
      rw [MvPolynomial.eval₂_rename]
      have : (Sum.elim MvPolynomial.X (fun _ : Fin 2 => (0 : Polynomials ℂ m)) ∘ Sum.inl) = MvPolynomial.X := by
        funext i; rfl
      rw [this]; exact MvPolynomial.eval₂_eta p
    obtain ⟨Q, hQ, hQ1⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp h1
    exact ⟨Q, hQ, hQ1⟩
  · rintro ⟨Q, hQ, hs⟩ c
    exact ⟨Q, hQ, by rw [Dev_certificateAt_eq, hs]; simp⟩

end APSCounting893.Main.Supplement
end
theorem solution : type_of% @APSCounting893.Main.Supplement.chk_pointwise_iff_global := @APSCounting893.Main.Supplement.chk_pointwise_iff_global
