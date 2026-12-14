-- Prove2me | solution 1 for NOFSeparation750.CodedGIP.AGBridge.onePoint_compatible_of_parameters
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:06:10.934501+00:00
-- url     : https://prove2.me/submissions/d1670eaa-3b70-461a-a4bf-8615f5899aa7

import Definitions.hex_52.hex_8c.Def_NOFSeparation750_CodedGIP_AGBridge

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open scoped BigOperators WithZero
noncomputable section
open NOFSeparation750.CodedGIP.AGBridge

namespace P2M_31003303

lemma prod_mem {F : Type} [Field F] [Finite F] {K : Type*} [Field K] [Algebra F K]
    (P : GlobalPlace F K) (k A B : ℕ) (hkA : k * A ≤ B)
    (f : Fin k → K) (hf : ∀ i, f i ∈ GlobalPlace.riemannRochSubmodule (poleDivisor P A)) :
    (∏ i, f i) ∈ GlobalPlace.riemannRochSubmodule (poleDivisor P B) := by
  intro Q
  change Q.valuation (∏ i, f i) ≤ WithZero.exp (poleDivisor P B Q)
  rw [map_prod]
  calc ∏ i, Q.valuation (f i) ≤ ∏ _i : Fin k, WithZero.exp (poleDivisor P A Q) := by
        apply Finset.prod_le_prod'
        intro i _
        exact hf i Q
    _ = WithZero.exp (k • poleDivisor P A Q) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, WithZero.exp_nsmul]
    _ = WithZero.exp (poleDivisor P (k * A) Q) := by
        rw [← nsmul_poleDivisor]; rfl
    _ ≤ WithZero.exp (poleDivisor P B Q) := by
        exact WithZero.exp_le_exp.mpr (poleDivisor_mono hkA Q)

end P2M_31003303

theorem solution
    {F : Type} [Field F] [Finite F] {K : Type*} [Field K] [Algebra F K] {r : ℕ}
    (E : K →ₗ[F] (Fin r → F)) (hone : E 1 = 1)
    (hmul : ∀ x y, E (x * y) = E x * E y) (P : GlobalPlace F K)
    (k A B g s : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (hs : 0 < s) (h6s : 6 ≤ s)
    (hW : rrEvaluationCode E (poleDivisor P B) ≠ ⊥) (hkA : k * A ≤ B)
    (hA3 : 3 ≤ A)
    (hA : 8 * (r : ℝ) / (s : ℝ) ≤ ((A + 1 : ℕ) : ℝ))
    (hB : 4 * (B + 1) ≤ r)
    (hdimQEC : A + g ≤ Module.finrank F (rrEvaluationCode E (poleDivisor P A)))
    (hdistQEC : r - B + 1 ≤
      NOFSeparation750.CodedGIP.distance (rrEvaluationCode E (poleDivisor P B))) :
    NOFSeparation750.CodedGIP.Compatible
      (rrEvaluationCode E (poleDivisor P A)) (rrEvaluationCode E (poleDivisor P B))
      k (6 / (s : ℝ)) (3 / 4) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h6s' : (6 : ℝ) ≤ s := by exact_mod_cast h6s
  refine ⟨hk, hr, by positivity, ?_, by norm_num, by norm_num, hW, ?_, ?_, ?_⟩
  · rw [div_le_one hs']; exact h6s'
  · unfold NOFSeparation750.CodedGIP.productCode
    rw [Submodule.span_le]
    rintro x ⟨a, rfl⟩
    have hex : ∀ i, ∃ f : GlobalPlace.riemannRochSubmodule (poleDivisor P A),
        E (f : K) = (a i).val := by
      intro i
      obtain ⟨f, hf⟩ := (a i).property
      exact ⟨f, hf⟩
    choose f hf using hex
    let Em : K →* (Fin r → F) :=
      { toFun := E, map_one' := hone, map_mul' := hmul }
    refine ⟨⟨∏ i, (f i : K),
      P2M_31003303.prod_mem P k A B hkA (fun i => (f i : K)) (fun i => (f i).property)⟩, ?_⟩
    change Em (∏ i, (f i : K)) = _
    rw [map_prod]
    funext t
    rw [Finset.prod_apply]
    refine Finset.prod_congr rfl ?_
    intro i _
    exact congrFun (hf i) t
  · have h1 : (6 / (s : ℝ)) * r = (3/4) * (8 * (r : ℝ) / s) := by
      field_simp; ring
    have h2 : ((A : ℝ) + g) ≤
        (Module.finrank F (rrEvaluationCode E (poleDivisor P A)) : ℝ) := by
      exact_mod_cast hdimQEC
    have h3 : (3 : ℝ) ≤ A := by exact_mod_cast hA3
    have hg : (0:ℝ) ≤ g := by positivity
    push_cast at hA
    rw [h1]
    linarith
  · have hBr : B ≤ r := by omega
    have h1 : ((r - B + 1 : ℕ) : ℝ) ≤
        (NOFSeparation750.CodedGIP.distance (rrEvaluationCode E (poleDivisor P B)) : ℝ) := by
      exact_mod_cast hdistQEC
    rw [Nat.cast_add, Nat.cast_sub hBr] at h1
    have h2 : (4 : ℝ) * (B + 1) ≤ r := by exact_mod_cast hB
    push_cast at h1
    linarith
