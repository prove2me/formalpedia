-- Prove2me | solution 1 for KeySchedules.Iterative.eq_11
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:02:00.432756+00:00
-- url     : https://prove2.me/submissions/018bb92b-27dc-4ff6-9666-adb762ae5226

import Mathlib
import Definitions.hex_00.hex_bc.Def_KeySchedules_Iterative_Schedule

open KeySchedules.Iterative

lemma ks11_path_iff {S : Type} (φ : Equiv.Perm S) (r : ℕ) (s : S) (z : Fin r → S) :
    statePath φ r s = z ↔ ∀ i, φ (pathInputs s z i) = z i := by
  constructor
  · rintro rfl i
    unfold pathInputs statePath
    by_cases hi : i.val = 0
    · simp [hi]
    · rw [dif_neg hi]
      have : i.val - 1 + 1 = i.val := by omega
      simp only [this, pow_succ', Equiv.Perm.mul_apply]
  · intro h
    funext ⟨i, hi⟩
    induction i with
    | zero => simpa [statePath, pathInputs] using h ⟨0, hi⟩
    | succ k ih =>
      have ih' := ih (by omega)
      have h' := h ⟨k + 1, hi⟩
      simp only [pathInputs, Nat.add_one_ne_zero, dif_neg, not_false_eq_true,
        Nat.add_sub_cancel] at h'
      simp only [statePath] at ih' ⊢
      rw [pow_succ', Equiv.Perm.mul_apply, ih']
      exact h'

lemma ks11_fibre {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} (A Z : Fin r ↪ S) :
    {φ : Equiv.Perm S | ∀ i, φ (A i) = Z i}.ncard * (Fintype.card S).descFactorial r
      = Fintype.card (Equiv.Perm S) := by
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_smul_eq_embedding A Z
  have hset : {φ : Equiv.Perm S | ∀ i, φ (A i) = Z i}
      = (τ * ·) '' (MulAction.stabilizer (Equiv.Perm S) A : Set (Equiv.Perm S)) := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    constructor
    · intro h
      refine ⟨τ⁻¹ * φ, ?_, by group⟩
      have hφ : φ • A = Z := by
        ext i
        simp [Function.Embedding.smul_apply, h i]
      rw [mul_smul, hφ, ← hτ, inv_smul_smul]
    · rintro ⟨ψ, hψ, rfl⟩ i
      have := congrArg (fun e : Fin r ↪ S => e i) hψ
      have h2 := congrArg (fun e : Fin r ↪ S => e i) hτ
      simp only [Function.Embedding.smul_apply, Equiv.Perm.smul_def] at this h2
      simp [Equiv.Perm.mul_apply, this, h2]
  have := Equiv.Perm.isMultiplyPretransitive S r
  have hemb : Fintype.card (Fin r ↪ S) = (Fintype.card S).descFactorial r := by
    simp [Fintype.card_embedding_eq]
  rw [hset, Set.ncard_image_of_injective _ (mul_right_injective τ), ← Nat.card_coe_set_eq,
    ← hemb, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← MulAction.index_stabilizer_of_transitive (Equiv.Perm S) A]
  exact Subgroup.card_mul_index _

theorem solution {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (r : ℕ) (hr : 1 ≤ r)
    (s : S) (z : Fin r → S) (hrS : r ≤ Fintype.card S) (hz : IsGood s z) :
    ({φ : Equiv.Perm S | statePath φ r s = z}.ncard : ℝ) / (Fintype.card (Equiv.Perm S) : ℝ)
        = 1 / ((Fintype.card S).descFactorial r : ℝ) ∧
    ((Fintype.card S : ℝ) ^ r)⁻¹ ≤ 1 / ((Fintype.card S).descFactorial r : ℝ) ∧
    ({U : Fin r → S | U = z}.ncard : ℝ) / (Fintype.card S : ℝ) ^ r
        = ((Fintype.card S : ℝ) ^ r)⁻¹ := by
  have hd : 0 < (Fintype.card S).descFactorial r := Nat.descFactorial_pos.mpr hrS
  refine ⟨?_, ?_, ?_⟩
  · have hf : {φ : Equiv.Perm S | ∀ i, φ (pathInputs s z i) = z i}.ncard
        * (Fintype.card S).descFactorial r = Fintype.card (Equiv.Perm S) :=
      ks11_fibre ⟨pathInputs s z, hz.1⟩ ⟨z, hz.2⟩
    have hset : {φ : Equiv.Perm S | statePath φ r s = z}
        = {φ : Equiv.Perm S | ∀ i, φ (pathInputs s z i) = z i} := by
      ext φ; exact ks11_path_iff φ r s z
    rw [hset, ← hf]
    have h1 : 0 < Fintype.card (Equiv.Perm S) := Fintype.card_pos
    rw [← hf] at h1
    have h2 := Nat.pos_of_mul_pos_right h1
    have : (0 : ℝ) < ((Fintype.card S).descFactorial r : ℝ) := by exact_mod_cast hd
    have h2' : (0 : ℝ) < ({φ : Equiv.Perm S | ∀ i, φ (pathInputs s z i) = z i}.ncard : ℝ) := by
      exact_mod_cast h2
    push_cast
    field_simp
  · have hle : ((Fintype.card S).descFactorial r : ℝ) ≤ (Fintype.card S : ℝ) ^ r := by
      exact_mod_cast Nat.descFactorial_le_pow _ _
    rw [one_div]
    exact inv_anti₀ (by exact_mod_cast hd) hle
  · simp
