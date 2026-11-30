-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.eq_4_conj_opt_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:20:45.501876+00:00
-- url     : https://prove2.me/submissions/960f03dc-ee86-45fc-9b1e-45cd34dd3a70

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline

open Matrix STOC2027BoolCSP.Approximation

namespace PipeEq4

variable {n k : ℕ}

/-- A signed `k`-conjunction on `n` variables is satisfied by exactly `2^{n-k}` assignments. -/
theorem card_sat (D : Conj n k) :
    (Finset.univ.filter fun x : Fin n → Bool => ∀ j, x (D.vars j) = D.sign j).card = 2 ^ (n - k) := by
  classical
  let t : Fin n → Finset Bool := fun i =>
    if h : ∃ j, D.vars j = i then {D.sign h.choose} else Finset.univ
  have hset : (Finset.univ.filter fun x : Fin n → Bool => ∀ j, x (D.vars j) = D.sign j) =
      Fintype.piFinset t := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · intro hx i
      split_ifs with h
      · rw [Finset.mem_singleton]
        have := hx h.choose
        rwa [h.choose_spec] at this
      · exact Finset.mem_univ _
    · intro hx j
      have h := hx (D.vars j)
      have he : ∃ j', D.vars j' = D.vars j := ⟨j, rfl⟩
      rw [dif_pos he, Finset.mem_singleton] at h
      rw [h, D.vars_inj he.choose_spec]
  rw [hset, Fintype.card_piFinset]
  have hcard : ∀ i, (t i).card = if ∃ j, D.vars j = i then 1 else 2 := by
    intro i; simp only [t]; split_ifs <;> simp
  simp_rw [hcard]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have himg : (Finset.univ.filter fun i : Fin n => ∃ j, D.vars j = i) = Finset.univ.image D.vars := by
    ext i; simp
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => ∃ j, D.vars j = i)
  rw [himg, Finset.card_image_of_injective _ D.vars_inj, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin] at h1
  omega

end PipeEq4

open PipeEq4 in
theorem solution (k : ℕ) (C : STOC2027BoolCSP.Approximation.ConjInstance k)
    (hC : C.Normalized) : ∃ x : Fin C.n → Bool, (1 : ℝ) / 2 ^ k ≤ C.val x := by
  classical
  have hM : 0 < C.M := by
    rcases Nat.eq_zero_or_pos C.M with h | h
    · exfalso
      have := hC.2
      have he : (Finset.univ : Finset (Fin C.M)) = ∅ := by
        rw [Finset.univ_eq_empty_iff]; rw [h]; exact Fin.isEmpty'
      rw [he, Finset.sum_empty] at this
      exact zero_ne_one this
    · exact h
  have hkn : k ≤ C.n := by
    have := Fintype.card_le_of_injective _ (C.clause ⟨0, hM⟩).vars_inj
    simpa using this
  have hsum : ∑ x : Fin C.n → Bool, C.val x = 2 ^ (C.n - k) := by
    unfold ConjInstance.val
    rw [Finset.sum_comm]
    have : ∀ c, ∑ x : Fin C.n → Bool, (C.w c : ℝ) * (if C.sat x c then 1 else 0) =
        (C.w c : ℝ) * 2 ^ (C.n - k) := by
      intro c
      rw [← Finset.mul_sum, Finset.sum_boole]
      congr 1
      have h := card_sat (C.clause c)
      have he : (Finset.univ.filter fun x : Fin C.n → Bool => C.sat x c = true) =
          Finset.univ.filter fun x : Fin C.n → Bool =>
            ∀ j, x ((C.clause c).vars j) = (C.clause c).sign j := by
        ext x; simp [ConjInstance.sat]
      rw [he, h]; push_cast; ring
    simp_rw [this]
    rw [← Finset.sum_mul]
    have h1 : ∑ c, (C.w c : ℝ) = 1 := by exact_mod_cast hC.2
    rw [h1, one_mul]
  have hconst : ∑ _x : Fin C.n → Bool, (1 : ℝ) / 2 ^ k = 2 ^ (C.n - k) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [show C.n = (C.n - k) + k by omega, pow_add]
    field_simp
    rw [show C.n - k + k - k = C.n - k by omega]
  obtain ⟨x, -, hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (hconst.trans hsum.symm).le
  exact ⟨x, hx⟩
