-- Prove2me | solution 1 for SpikyCVP.fact_2_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:15:00.404994+00:00
-- url     : https://prove2.me/submissions/90e86df5-d02d-4174-bb24-8dd8b3278d8a

import Mathlib
import Definitions.hex_52.hex_5d.Def_PNormReg_Norms
import Definitions.hex_19.hex_2a.Def_SpikyCVP_latt

open PNormReg SpikyCVP

lemma spiky_mulVec_inj {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (hB : LinearIndependent ℝ B.transpose) (g : Fin n → ℝ) (hg : B.mulVec g = 0) : g = 0 := by
  have hB' : LinearIndependent ℝ (fun i : Fin n => fun j : Fin m => B j i) := hB
  rw [Fintype.linearIndependent_iff] at hB'
  funext i
  refine hB' g ?_ i
  rw [← hg]
  funext j
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma spiky_coset_eq {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℤ) (c : Fin n → Fin 2) :
    (2 : ℝ) • B.mulVec (fun i => (z i : ℝ)) + B.mulVec (fun i => ((c i : ℕ) : ℝ)) =
      B.mulVec (fun i => ((2 * z i + ((c i : ℕ) : ℤ) : ℤ) : ℝ)) := by
  have : (fun i => ((2 * z i + ((c i : ℕ) : ℤ) : ℤ) : ℝ)) =
      (2 : ℝ) • (fun i => (z i : ℝ)) + (fun i => ((c i : ℕ) : ℝ)) := by
    funext i; simp
  rw [this, Matrix.mulVec_add, Matrix.mulVec_smul]

theorem solution {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (hB : LinearIndependent ℝ B.transpose) :
    ((∀ c : Fin n → Fin 2, twoLPlus B (B.mulVec fun i => ((c i : ℕ) : ℝ)) ⊆ latt B) ∧
      ∀ x ∈ latt B, ∃! c : Fin n → Fin 2, x ∈ twoLPlus B (B.mulVec fun i => ((c i : ℕ) : ℝ))) ∧
    (∀ (c : Fin n → Fin 2) (x y : Fin m → ℝ),
      x ∈ twoLPlus B (B.mulVec fun i => ((c i : ℕ) : ℝ)) →
      y ∈ twoLPlus B (B.mulVec fun i => ((c i : ℕ) : ℝ)) →
      (1 / 2 : ℝ) • (x + y) ∈ latt B) ∧
    ((∀ x ∈ latt B, ∀ j, ∃ k : ℤ, x j = k) →
      ∀ (c : Fin n → Fin 2) (x y : Fin m → ℝ),
        x ∈ twoLPlus B (B.mulVec fun i => ((c i : ℕ) : ℝ)) →
        y ∈ twoLPlus B (B.mulVec fun i => ((c i : ℕ) : ℝ)) → x ≠ y →
        2 ≤ l2Norm (x - y)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro c x ⟨z, rfl⟩
    exact ⟨_, spiky_coset_eq B z c⟩
  · rintro x ⟨z, rfl⟩
    let c : Fin n → Fin 2 := fun i => ⟨(z i % 2).toNat, by omega⟩
    have hc : ∀ i, z i = 2 * (z i / 2) + ((c i : ℕ) : ℤ) := by
      intro i; simp only [c]; omega
    refine ⟨c, ⟨fun i => z i / 2, ?_⟩, ?_⟩
    · rw [spiky_coset_eq]
      congr 1; funext i; rw [← hc i]
    · rintro c' ⟨z', hz'⟩
      rw [spiky_coset_eq] at hz'
      have h0 : B.mulVec ((fun i => (z i : ℝ)) - fun i => ((2 * z' i + ((c' i : ℕ) : ℤ) : ℤ) : ℝ)) = 0 := by
        rw [Matrix.mulVec_sub, hz', sub_self]
      have h1 := spiky_mulVec_inj B hB _ h0
      funext i
      have h2 := congrFun h1 i
      simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h2
      have h3 : z i = 2 * z' i + ((c' i : ℕ) : ℤ) := by exact_mod_cast h2
      have h4 := hc i
      apply Fin.ext
      have := (c i).isLt
      have := (c' i).isLt
      omega
  · rintro c x y ⟨z, rfl⟩ ⟨z', rfl⟩
    refine ⟨fun i => z i + z' i + ((c i : ℕ) : ℤ), ?_⟩
    have : (fun i => ((z i + z' i + ((c i : ℕ) : ℤ) : ℤ) : ℝ)) =
        (fun i => (z i : ℝ)) + (fun i => (z' i : ℝ)) + (fun i => ((c i : ℕ) : ℝ)) := by
      funext i; simp
    rw [this, Matrix.mulVec_add, Matrix.mulVec_add]
    module
  · rintro hint c x y ⟨z, rfl⟩ ⟨z', rfl⟩ hxy
    set v := B.mulVec (fun i => ((z i - z' i : ℤ) : ℝ)) with hv
    have hdiff : (2 : ℝ) • B.mulVec (fun i => (z i : ℝ)) + B.mulVec (fun i => ((c i : ℕ) : ℝ)) -
        ((2 : ℝ) • B.mulVec (fun i => (z' i : ℝ)) + B.mulVec (fun i => ((c i : ℕ) : ℝ))) =
        (2 : ℝ) • v := by
      have : (fun i => ((z i - z' i : ℤ) : ℝ)) = (fun i => (z i : ℝ)) - (fun i => (z' i : ℝ)) := by
        funext i; simp
      rw [hv, this, Matrix.mulVec_sub]
      module
    rw [hdiff]
    have hvne : v ≠ 0 := by
      intro h0; apply hxy
      rw [← sub_eq_zero, hdiff, h0, smul_zero]
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hvne (funext hcon)
    obtain ⟨k, hk⟩ := hint v ⟨_, rfl⟩ j
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hj hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ k ^ 2 := by
        rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith
      exact_mod_cast this
    unfold l2Norm
    apply Real.le_sqrt_of_sq_le
    calc (2 : ℝ) ^ 2 ≤ ((2 : ℝ) • v) j ^ 2 := by
          simp only [Pi.smul_apply, smul_eq_mul, hk]; nlinarith
      _ ≤ ∑ i, ((2 : ℝ) • v) i ^ 2 :=
          Finset.single_le_sum (f := fun i => ((2 : ℝ) • v) i ^ 2) (fun i _ => sq_nonneg _)
            (Finset.mem_univ j)
