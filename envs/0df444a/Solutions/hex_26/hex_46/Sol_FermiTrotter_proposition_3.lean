-- Prove2me | solution 1 for FermiTrotter.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:35:41.410194+00:00
-- url     : https://prove2.me/submissions/0cac9d4d-18cb-4de6-b602-25795e2c439a

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- A vector lies in the η-electron subspace iff its coordinates vanish off weight `η`. -/
theorem mem_etaSpace_iff {n η : ℕ} (ψ : Vec n) :
    ψ ∈ etaSpace n η ↔ ∀ c : RealTsirelson.Fock n, weight c ≠ η → ψ c = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, rfl⟩ := hx
      intro c hc
      have : c ≠ d := fun h => hc (h ▸ hd)
      simp [basisVec, this]
    | zero => intro c _; simp
    | add x y _ _ hx hy => intro c hc; simp [hx c hc, hy c hc]
    | smul a x _ hx => intro c hc; simp [hx c hc]
  · intro h
    have hψ : ψ = ∑ c, ψ c • basisVec c := by
      ext d
      simp [basisVec, Pi.single_apply]
    rw [hψ]
    refine Submodule.sum_mem _ fun c _ => ?_
    by_cases hc : weight c = η
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)
    · simp [h c hc]

/-- `X` is number-preserving iff its matrix entries between configurations of different
weight vanish. -/
theorem isNumberPreserving_iff {n : ℕ} (X : Op n) :
    IsNumberPreserving X ↔
      ∀ c c' : RealTsirelson.Fock n, weight c' ≠ weight c → X c' c = 0 := by
  constructor
  · intro h c c' hcc
    have hb : basisVec c ∈ etaSpace n (weight c) := Submodule.subset_span ⟨c, rfl, rfl⟩
    have := (mem_etaSpace_iff _).1 (h _ _ hb) c' hcc
    simpa [act, basisVec, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using this
  · intro h η ψ hψ
    rw [mem_etaSpace_iff] at hψ ⊢
    intro c' hc'
    simp only [act, Matrix.toLpLin_apply]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : weight c = η
    · rw [h c c' (hc ▸ hc'), zero_mul]
    · rw [hψ c hc, mul_zero]

end FermiTrotter

open FermiTrotter in
theorem solution (n : ℕ) :
    IsNumberPreserving (1 : Op n) ∧
    (∀ (X Y : Op n) (lam mu : ℂ), IsNumberPreserving X → IsNumberPreserving Y →
      IsNumberPreserving (lam • X + mu • Y)) ∧
    (∀ X Y : Op n, IsNumberPreserving X → IsNumberPreserving Y → IsNumberPreserving (X * Y)) ∧
    (∀ X : Op n, IsNumberPreserving X → IsNumberPreserving Xᴴ) ∧
    (∀ (X : ℕ → Op n) (L : Op n), (∀ i, IsNumberPreserving (X i)) →
      Filter.Tendsto X Filter.atTop (nhds L) → IsNumberPreserving L) := by
  simp only [isNumberPreserving_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c c' h
    exact Matrix.one_apply_ne (fun e => h (e ▸ rfl))
  · intro X Y lam mu hX hY c c' h
    simp [hX c c' h, hY c c' h]
  · intro X Y hX hY c c' h
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hd : weight c' = weight d
    · rw [hY c d (hd ▸ h), mul_zero]
    · rw [hX d c' hd, zero_mul]
  · intro X hX c c' h
    simp [Matrix.conjTranspose_apply, hX c' c (Ne.symm h)]
  · intro X L hX hL c c' h
    have ht : Filter.Tendsto (fun i => X i c' c) Filter.atTop (nhds (L c' c)) :=
      ((continuous_id.matrix_elem c' c).tendsto L).comp hL
    simp only [hX _ c c' h] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht |>.symm
