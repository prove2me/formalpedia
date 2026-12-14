-- Prove2me | solution 1 for SqueezeSense.lemma_52
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:50:36.752722+00:00
-- url     : https://prove2.me/submissions/ad2cabb4-a9a5-4358-9061-0c321324b218

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic

open MeasureTheory ProbabilityTheory

open SqueezeSense

namespace P2M_4094e83b

/-- If the rows do not span, some nonzero vector is orthogonal to all of them. -/
lemma exists_kernel {T N : ℕ} (xs : Fin N → Fin T → ZMod 2)
    (h : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range xs)) ≠ T) :
    ∃ v : Fin T → ZMod 2, v ≠ 0 ∧ ∀ i, ∑ j, xs i j * v j = 0 := by
  have hlt : Submodule.span (ZMod 2) (Set.range xs) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply h
    rw [htop, finrank_top, Module.finrank_fin_fun]
  obtain ⟨f, hf0, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  refine ⟨fun j => f (fun k => if j = k then 1 else 0), ?_, ?_⟩
  · intro hv
    apply hf0
    apply LinearMap.ext
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    have hv' : ∀ j, f (fun k => if j = k then (1 : ZMod 2) else 0) = 0 := fun j => congrFun hv j
    simp [hv']
  · intro i
    have hxi : xs i ∈ Submodule.span (ZMod 2) (Set.range xs) := Submodule.subset_span ⟨i, rfl⟩
    have hfx : f (xs i) = 0 := by
      have hm : f (xs i) ∈ (Submodule.span (ZMod 2) (Set.range xs)).map f :=
        Submodule.mem_map_of_mem hxi
      rw [hfW] at hm
      exact (Submodule.mem_bot _).1 hm
    rw [LinearMap.pi_apply_eq_sum_univ f (xs i)] at hfx
    simpa [smul_eq_mul] using hfx

/-- The kernel of a nonzero functional has at most `2^(T-1)` elements. -/
lemma card_kernel_le {T : ℕ} (hT : 1 ≤ T) (v : Fin T → ZMod 2) (hv : v ≠ 0) :
    (Finset.univ.filter (fun w : Fin T → ZMod 2 => ∑ j, w j * v j = 0)).card ≤ 2 ^ (T - 1) := by
  obtain ⟨j0, hj0⟩ : ∃ j0, v j0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (funext hcon)
  set K := Finset.univ.filter (fun w : Fin T → ZMod 2 => ∑ j, w j * v j = 0) with hK
  set Kc := Finset.univ.filter (fun w : Fin T → ZMod 2 => ¬ (∑ j, w j * v j = 0)) with hKc
  set e : Fin T → ZMod 2 := Pi.single j0 1 with he
  have hshift : ∀ w : Fin T → ZMod 2,
      ∑ j, (w + e) j * v j = ∑ j, w j * v j + v j0 := by
    intro w
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, he, Pi.single_apply]
    simp
  have hle : K.card ≤ Kc.card := by
    apply Finset.card_le_card_of_injOn (fun w => w + e)
    · intro w hw
      simp only [hK, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
      simp only [hKc, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [hshift, hw, zero_add]
      exact hj0
    · intro a _ b _ hab
      simpa using hab
  have hsum : K.card + Kc.card = 2 ^ T := by
    rw [hK, hKc, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h2 : 2 ^ T = 2 * 2 ^ (T - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

/-- The number of tuples all of whose entries lie in the kernel of `v`. -/
lemma card_bad_v_le {T N : ℕ} (hT : 1 ≤ T) (v : Fin T → ZMod 2) (hv : v ≠ 0) :
    (Finset.univ.filter (fun xs : Fin N → Fin T → ZMod 2 => ∀ i, ∑ j, xs i j * v j = 0)).card
      ≤ 2 ^ ((T - 1) * N) := by
  have heq : (Finset.univ.filter (fun xs : Fin N → Fin T → ZMod 2 => ∀ i, ∑ j, xs i j * v j = 0))
      = Fintype.piFinset (fun _ : Fin N =>
          Finset.univ.filter (fun w : Fin T → ZMod 2 => ∑ j, w j * v j = 0)) := by
    ext xs
    simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset_const, pow_mul]
  exact Nat.pow_le_pow_left (card_kernel_le hT v hv) N

lemma exponent_ineq (T : ℕ) (hT : 1 ≤ T) :
    3 + T + (T - 1) * (25 * T) ≤ 25 * T * T := by
  obtain ⟨s, rfl⟩ : ∃ s, T = s + 1 := ⟨T - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

end P2M_4094e83b

open P2M_4094e83b in
theorem solution (T : ℕ) (hT : 1 ≤ T) :
    Real.sqrt (3 / 4) ≤
      ((Finset.univ.filter fun xs : Fin (25 * T) → Fin T → ZMod 2 =>
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range xs)) = T).card : ℝ) /
        (2 : ℝ) ^ (25 * T * T) := by
  set S := (Finset.univ.filter fun xs : Fin (25 * T) → Fin T → ZMod 2 =>
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range xs)) = T) with hS
  set B := (Finset.univ.filter fun xs : Fin (25 * T) → Fin T → ZMod 2 =>
          ¬ (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range xs)) = T)) with hB
  have htot : S.card + B.card = 2 ^ (25 * T * T) := by
    rw [hS, hB, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul]
    congr 1
    ring
  -- B is covered by the union over nonzero `v` of the tuples orthogonal to `v`
  have hsub : B ⊆ (Finset.univ.filter (fun v : Fin T → ZMod 2 => v ≠ 0)).biUnion
      (fun v => Finset.univ.filter
        (fun xs : Fin (25 * T) → Fin T → ZMod 2 => ∀ i, ∑ j, xs i j * v j = 0)) := by
    intro xs hxs
    rw [hB, Finset.mem_filter] at hxs
    obtain ⟨v, hv0, hv⟩ := exists_kernel xs hxs.2
    rw [Finset.mem_biUnion]
    exact ⟨v, by simp [hv0], by simp [hv]⟩
  have hBcard : B.card ≤ 2 ^ T * 2 ^ ((T - 1) * (25 * T)) := by
    calc B.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin T → ZMod 2 => v ≠ 0),
            (Finset.univ.filter
              (fun xs : Fin (25 * T) → Fin T → ZMod 2 => ∀ i, ∑ j, xs i j * v j = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin T → ZMod 2 => v ≠ 0),
            2 ^ ((T - 1) * (25 * T)) := by
          apply Finset.sum_le_sum
          intro v hv
          rw [Finset.mem_filter] at hv
          exact card_bad_v_le hT v hv.2
      _ = (Finset.univ.filter (fun v : Fin T → ZMod 2 => v ≠ 0)).card *
            2 ^ ((T - 1) * (25 * T)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ T * 2 ^ ((T - 1) * (25 * T)) := by
          apply Nat.mul_le_mul_right
          calc (Finset.univ.filter (fun v : Fin T → ZMod 2 => v ≠ 0)).card
              ≤ (Finset.univ : Finset (Fin T → ZMod 2)).card := Finset.card_filter_le _ _
            _ = 2 ^ T := by
              rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h8 : 8 * B.card ≤ 2 ^ (25 * T * T) := by
    calc 8 * B.card ≤ 8 * (2 ^ T * 2 ^ ((T - 1) * (25 * T))) := Nat.mul_le_mul_left _ hBcard
      _ = 2 ^ (3 + T + (T - 1) * (25 * T)) := by
          rw [pow_add, pow_add]
          norm_num
          ring
      _ ≤ 2 ^ (25 * T * T) := Nat.pow_le_pow_right (by norm_num) (exponent_ineq T hT)
  have h7 : 7 * 2 ^ (25 * T * T) ≤ 8 * S.card := by omega
  have h7R : (7 : ℝ) * (2 : ℝ) ^ (25 * T * T) ≤ 8 * (S.card : ℝ) := by
    exact_mod_cast h7
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (25 * T * T) := by positivity
  have hsq : Real.sqrt (3 / 4) ≤ 7 / 8 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  calc Real.sqrt (3 / 4) ≤ 7 / 8 := hsq
    _ ≤ (S.card : ℝ) / (2 : ℝ) ^ (25 * T * T) := by
      rw [le_div_iff₀ hpos]
      linarith

