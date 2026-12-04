-- Prove2me | solution 1 for QTolTest1673.Unified.lemma_2_3_mass
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:53:12.502149+00:00
-- url     : https://prove2.me/submissions/f0fafbd9-928f-46a5-93f6-b341fff65b50

import Definitions.hex_07.hex_df.Def_FourierDimTesting102_Quantum_Model

/-!
Informal proof. Write `S = V^⊥` and `a u = f̂(u)` for `u ∈ V`, `0` otherwise.
1. `(V^⊥)^⊥ = V`: a functional vanishing on `V` is `v ↦ v·h` with `h ∈ V^⊥`, then use
   `dualAnnihilator_dualCoannihilator_eq`.
2. `∑_{h ∈ S} χ_u(h)` is `|S|` for `u ∈ V` and `0` otherwise (shift by `h₀ ∈ S` with `χ_u(h₀) = -1`).
3. Fourier-expand `f(x+h)` and average over `h ∈ S`: `m_V(x) = ∑_u a u χ_u(x)`.
4. Orthogonality of characters gives `E_x m_V(x)² = ∑_u (a u)² = W_V`.
-/

open FourierDimTesting102.Quantum

lemma qtm_pow_add (a b : ZMod 2) :
    (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val = (-1 : ℝ) ^ (a + b).val := by
  rw [← pow_add, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two]

lemma qtm_chi_mul {n : ℕ} (u v x : V n) : chi u x * chi v x = chi (u + v) x := by
  unfold chi
  rw [qtm_pow_add, add_dotProduct]

lemma qtm_card (n : ℕ) : ((Fintype.card (V n) : ℕ) : ℝ) = 2 ^ n := by
  simp [ZMod.card]

lemma qtm_add_eq_zero {n : ℕ} (u v : V n) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    funext i
    have h' := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at h'
    have : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact this _ _ h'
  · rintro rfl
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    have : ∀ a : ZMod 2, a + a = 0 := by decide
    exact this _

lemma qtm_sum_chi {n : ℕ} (w : V n) :
    ∑ x : V n, chi w x = if w = 0 then (2 : ℝ) ^ n else 0 := by
  split_ifs with hw
  · subst hw
    have h0 : ∀ x : V n, chi (0 : V n) x = 1 := fun x => by
      unfold chi
      rw [zero_dotProduct, ZMod.val_zero, pow_zero]
    simp only [h0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, qtm_card]
  · exact sum_chi_eq_zero hw

lemma qtm_orth {n : ℕ} (u v : V n) :
    ∑ x : V n, chi u x * chi v x = if u = v then (2 : ℝ) ^ n else 0 := by
  simp only [qtm_chi_mul, qtm_sum_chi, qtm_add_eq_zero]

lemma qtm_dual {n : ℕ} (x y : V n) :
    ∑ u : V n, chi u y * chi u x = if y = x then (2 : ℝ) ^ n else 0 := by
  simp only [chi_comm _ y, chi_comm _ x]
  exact qtm_orth y x

lemma qtm_expand {n : ℕ} (f : BoolFn n) (x : V n) :
    toSign f x = ∑ u : V n, coeff f u * chi u x := by
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  unfold coeff QAlgorithms.boolFourier
  have : ∀ u : V n, ((2 : ℝ) ^ n)⁻¹ * (∑ y : V n, toSign f y * (-1 : ℝ) ^ (u ⬝ᵥ y).val) *
      chi u x = ((2 : ℝ) ^ n)⁻¹ * ∑ y : V n, toSign f y * (chi u y * chi u x) := by
    intro u
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [chi]
    ring
  rw [Finset.sum_congr rfl (fun u _ => this u), ← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, qtm_dual, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  field_simp

lemma qtm_dual_apply {n : ℕ} (φ : Module.Dual (ZMod 2) (V n)) (v : V n) :
    φ v = v ⬝ᵥ (fun i => φ (Pi.single i 1)) := by
  rw [LinearMap.pi_apply_eq_sum_univ φ v, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

lemma qtm_perp_perp {n : ℕ} (W : Submodule (ZMod 2) (V n)) (u : V n)
    (hu : ∀ h ∈ perp W, u ⬝ᵥ h = 0) : u ∈ W := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W), Submodule.mem_dualCoannihilator]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  rw [qtm_dual_apply φ u]
  refine hu _ fun v hv => ?_
  rw [← qtm_dual_apply φ v]
  exact hφ v hv

open Classical in
lemma qtm_sum_perp {n : ℕ} (W : Submodule (ZMod 2) (V n)) (u : V n) :
    ∑ h ∈ Finset.univ.filter (fun h => h ∈ perp W), chi u h =
      if u ∈ W then ((Finset.univ.filter (fun h => h ∈ perp W)).card : ℝ) else 0 := by
  split_ifs with hu
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [Finset.mem_filter] at hh
    simp [chi, hh.2 u hu]
  · obtain ⟨h₀, hh₀, hne⟩ : ∃ h₀ ∈ perp W, u ⬝ᵥ h₀ ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hu (qtm_perp_perp W u hc)
    have hone : u ⬝ᵥ h₀ = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hne
    have he : chi u h₀ = -1 := by simp [chi, hone, ZMod.val_one]
    have hinv : ∀ h : V n, h + h₀ + h₀ = h := fun h => by
      rw [add_assoc, (qtm_add_eq_zero h₀ h₀).mpr rfl, add_zero]
    have hshift : ∑ h ∈ Finset.univ.filter (fun h => h ∈ perp W), chi u (h + h₀) =
        ∑ h ∈ Finset.univ.filter (fun h => h ∈ perp W), chi u h := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Fintype.sum_equiv (Equiv.addRight h₀) _ _ fun h => ?_
      by_cases hh : h ∈ perp W
      · simp [hh, (perp W).add_mem hh hh₀]
      · have : h + h₀ ∉ perp W := fun h' => hh (by simpa [hinv] using (perp W).add_mem h' hh₀)
        simp [hh, this]
    simp only [chi_add_right, he, mul_neg, mul_one, Finset.sum_neg_distrib] at hshift
    linarith

open Classical in
lemma qtm_cosetAverage {n : ℕ} (W : Submodule (ZMod 2) (V n)) (f : BoolFn n) (x : V n) :
    cosetAverage W f x = ∑ u : V n, (if u ∈ W then coeff f u else 0) * chi u x := by
  have hc : ((Finset.univ.filter (fun h => h ∈ perp W)).card : ℝ) ≠ 0 := by
    have : (0 : V n) ∈ Finset.univ.filter (fun h => h ∈ perp W) := by
      simp [(perp W).zero_mem]
    exact_mod_cast (Finset.card_pos.mpr ⟨_, this⟩).ne'
  unfold cosetAverage
  simp only [qtm_expand f, chi_add_right]
  rw [Finset.sum_comm]
  have : ∀ u : V n, ∑ h ∈ Finset.univ.filter (fun h => h ∈ perp W),
      coeff f u * (chi u x * chi u h) =
      coeff f u * chi u x * ∑ h ∈ Finset.univ.filter (fun h => h ∈ perp W), chi u h := by
    intro u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => by ring
  simp only [this, qtm_sum_perp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · field_simp
  · simp

lemma qtm_parseval {n : ℕ} (a : V n → ℝ) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ x : V n, (∑ u : V n, a u * chi u x) ^ 2 = ∑ u : V n, a u ^ 2 := by
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have : ∀ x : V n, (∑ u : V n, a u * chi u x) ^ 2 =
      ∑ u : V n, ∑ v : V n, a u * a v * (chi u x * chi v x) := by
    intro x
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  simp only [this]
  rw [Finset.sum_comm]
  have h3 : ∀ u : V n, ∑ x : V n, ∑ v : V n, a u * a v * (chi u x * chi v x) = a u ^ 2 * 2 ^ n := by
    intro u
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, qtm_orth, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring
  simp only [h3, ← Finset.sum_mul]
  field_simp

open Classical in
theorem solution {n : ℕ} (W : Submodule (ZMod 2) (V n)) (f : BoolFn n) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ x : V n, cosetAverage W f x ^ 2 = wtIn f W := by
  simp only [qtm_cosetAverage, qtm_parseval, wtIn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp
