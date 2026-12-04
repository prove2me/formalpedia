-- Prove2me | solution 1 for QTolTest1673.Unified.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:55:44.505677+00:00
-- url     : https://prove2.me/submissions/b8d704e3-5e00-440a-8185-c91458132e16

import Definitions.hex_5f.hex_36.Def_QTolTest1673_Unified_Classes

/-!
Informal proof. Write `S = V^⊥`, `c = |S|`, `m = m_V`, `E` the uniform average on `F₂ⁿ`.
1. Mass identity `E m² = W_V` (Lemma 2.3), reproved inline as in the Lemma 2.3 solution.
2. `m(x + z) = m(x)` for `z ∈ S`, and `|m| ≤ 1`.
3. For block-constant `g`, shifting `x ↦ x + h` (`h ∈ S`) gives `E f g = E m g ≤ E |m|`; the
   block-constant `g = sign m` attains it. So `corr(f, C_V) = E |m|`.
4. `dist(f, g) = (1 - corr(f, g))/2`, hence `dist(f, C_V) = (1 - E |m|)/2`.
5. `(E |m|)² ≤ E m²` (Cauchy–Schwarz) and `E m² ≤ E |m|` (from `|m| ≤ 1`), with step 1.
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
lemma qtm_mass {n : ℕ} (W : Submodule (ZMod 2) (V n)) (f : BoolFn n) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ x : V n, cosetAverage W f x ^ 2 = wtIn f W := by
  simp only [qtm_cosetAverage, qtm_parseval, wtIn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

open QTolTest1673.Unified

lemma qtm_toSign_sq {n : ℕ} (f : BoolFn n) (x : V n) : toSign f x * toSign f x = 1 := by
  simp only [toSign, signOf]; split_ifs <;> norm_num

lemma qtm_abs_toSign {n : ℕ} (f : BoolFn n) (x : V n) : |toSign f x| = 1 := by
  simp only [toSign, signOf]; split_ifs <;> norm_num

open Classical in
lemma qtm_card_pos {n : ℕ} (W : Submodule (ZMod 2) (V n)) :
    (0 : ℝ) < ((Finset.univ.filter (fun h => h ∈ perp W)).card : ℝ) := by
  have : (0 : V n) ∈ Finset.univ.filter (fun h => h ∈ perp W) := by
    simp [(perp W).zero_mem]
  exact_mod_cast Finset.card_pos.mpr ⟨_, this⟩

open Classical in
lemma qtm_abs_le_one {n : ℕ} (W : Submodule (ZMod 2) (V n)) (f : BoolFn n) (x : V n) :
    |cosetAverage W f x| ≤ 1 := by
  have hc := qtm_card_pos W
  unfold cosetAverage
  rw [abs_mul, abs_inv, abs_of_pos hc, inv_mul_le_iff₀ hc, mul_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [qtm_abs_toSign]

open Classical in
lemma qtm_avg_shift {n : ℕ} (W : Submodule (ZMod 2) (V n)) (f : BoolFn n) (x z : V n)
    (hz : z ∈ perp W) : cosetAverage W f (x + z) = cosetAverage W f x := by
  unfold cosetAverage
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.addLeft z) _ _ fun h => ?_
  by_cases hh : h ∈ perp W
  · simp [hh, (perp W).add_mem hz hh, add_assoc]
  · have : z + h ∉ perp W := fun h' => hh (by
      simpa [← add_assoc, (qtm_add_eq_zero z z).mpr rfl] using (perp W).add_mem hz h')
    simp [hh, this]

open Classical in
lemma qtm_corr_block {n : ℕ} (W : Submodule (ZMod 2) (V n)) (f g : BoolFn n)
    (hg : g ∈ blockConst W) :
    ∑ x : V n, toSign f x * toSign g x = ∑ x : V n, cosetAverage W f x * toSign g x := by
  have hc := (qtm_card_pos W).ne'
  set S := Finset.univ.filter (fun h => h ∈ perp W)
  have hsh : ∀ h ∈ S, ∑ x : V n, toSign f (x + h) * toSign g x =
      ∑ x : V n, toSign f x * toSign g x := by
    intro h hh
    rw [Finset.mem_filter] at hh
    have : ∀ x : V n, toSign g x = toSign g (x + h) := fun x => by
      simp only [toSign, hg x h hh.2]
    rw [Finset.sum_congr rfl fun x _ => congrArg (toSign f (x + h) * ·) (this x)]
    exact Fintype.sum_equiv (Equiv.addRight h) _ _ fun _ => rfl
  have hsum : ∑ h ∈ S, ∑ x : V n, toSign f (x + h) * toSign g x =
      (S.card : ℝ) * ∑ x : V n, toSign f x * toSign g x := by
    rw [Finset.sum_congr rfl hsh, Finset.sum_const, nsmul_eq_mul]
  unfold cosetAverage
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm, hsum, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

lemma qtm_boolDist {n : ℕ} (f g : BoolFn n) : boolDist f g = (1 - corr f g) / 2 := by
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have key : ∑ x : V n, toSign f x * toSign g x =
      (2 : ℝ) ^ n - 2 * ((Finset.univ.filter fun x => f x ≠ g x).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← qtm_card, Fintype.card,
      Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [toSign, signOf]
    cases f x <;> cases g x <;> norm_num
  unfold boolDist corr
  rw [key]
  field_simp
  ring

open Classical in
theorem solution {n : ℕ} (W : Submodule (ZMod 2) (V n)) (f : BoolFn n) :
    QTolTest1673.Unified.corrToSet f (QTolTest1673.Unified.blockConst W) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ x : V n, |cosetAverage W f x| ∧
      distToSet f (QTolTest1673.Unified.blockConst W) =
        (1 - ((2 : ℝ) ^ n)⁻¹ * ∑ x : V n, |cosetAverage W f x|) / 2 ∧
      QTolTest1673.Unified.corrToSet f (QTolTest1673.Unified.blockConst W) ^ 2 ≤ wtIn f W ∧
      wtIn f W ≤ QTolTest1673.Unified.corrToSet f (QTolTest1673.Unified.blockConst W) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set m := cosetAverage W f with hm
  set A := ((2 : ℝ) ^ n)⁻¹ * ∑ x : V n, |m x| with hA
  -- every block-constant g has corr ≤ A
  have hle : ∀ g ∈ blockConst W, corr f g ≤ A := by
    intro g hg
    unfold corr
    rw [qtm_corr_block W f g hg, hA]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
    calc m x * toSign g x ≤ |m x * toSign g x| := le_abs_self _
      _ = |m x| := by rw [abs_mul, qtm_abs_toSign, mul_one]
  -- the sign of m attains it
  set gs : BoolFn n := fun x => decide (m x < 0) with hgs
  have hgs_mem : gs ∈ blockConst W := by
    intro x z hz
    simp only [hgs, hm, qtm_avg_shift W f x z hz]
  have hgs_corr : corr f gs = A := by
    unfold corr
    rw [qtm_corr_block W f gs hgs_mem, hA]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hgs, toSign, signOf]
    by_cases hx : m x < 0
    · rw [show cosetAverage W f x = m x from rfl]
      simp [hx, abs_of_neg hx]
    · rw [show cosetAverage W f x = m x from rfl]
      simp [hx, abs_of_nonneg (not_lt.mp hx)]
  have hbdd : BddAbove (corr f '' blockConst W) := ((Set.toFinite _).image _).bddAbove
  have hcorr : corrToSet f (blockConst W) = A := by
    apply le_antisymm
    · obtain ⟨g, hg, hgc⟩ := exists_corr_eq_corrToSet f (blockConst_nonempty W)
      rw [← hgc]; exact hle g hg
    · rw [← hgs_corr]; exact le_csSup hbdd ⟨gs, hgs_mem, rfl⟩
  have hdist : distToSet f (blockConst W) = (1 - A) / 2 := by
    apply le_antisymm
    · rw [← hgs_corr, ← qtm_boolDist]
      exact csInf_le ((Set.toFinite _).image _).bddBelow ⟨gs, hgs_mem, rfl⟩
    · obtain ⟨g, hg, hgd⟩ := exists_boolDist_eq_distToSet f (blockConst_nonempty W)
      rw [← hgd, qtm_boolDist]
      linarith [hle g hg]
  have hmass := qtm_mass W f
  refine ⟨hcorr, hdist, ?_, ?_⟩
  · rw [hcorr, ← hmass, hA]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x : V n => |m x|)
    simp only [Finset.card_univ, qtm_card, sq_abs] at hcs
    rw [mul_pow, inv_pow, sq ((2 : ℝ) ^ n), mul_inv]
    calc ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (∑ x : V n, |m x|) ^ 2
        ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * ∑ x : V n, m x ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ x : V n, m x ^ 2 := by field_simp
  · rw [hcorr, ← hmass, hA]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
    rw [← sq_abs]
    have h1 := qtm_abs_le_one W f x
    nlinarith [abs_nonneg (m x)]
