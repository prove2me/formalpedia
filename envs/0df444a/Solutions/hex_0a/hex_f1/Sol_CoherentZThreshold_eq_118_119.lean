-- Prove2me | solution 1 for CoherentZThreshold.eq_118_119
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T12:50:45.29391+00:00
-- url     : https://prove2.me/submissions/5a6fd088-8ffd-472f-bfa5-ead7b1c5f0ae

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

theorem czt_tools (N : ℕ) :
    (∀ a ξ : CoherentZThreshold.F2Vec N, CoherentZThreshold.fourier (CoherentZThreshold.character a) ξ = if ξ = a then 1 else 0) ∧
    (∀ f g : CoherentZThreshold.F2Vec N → ℂ,
      CoherentZThreshold.fourierOneNorm (fun x => f x * g x) ≤ CoherentZThreshold.fourierOneNorm f * CoherentZThreshold.fourierOneNorm g) := by
  classical
  have sgn_add : ∀ a b : ZMod 2, CoherentZThreshold.sgn (a + b) = CoherentZThreshold.sgn a * CoherentZThreshold.sgn b := by
    have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    intro a b
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> simp [CoherentZThreshold.sgn, h11, h10]
  have char_add : ∀ ξ η y : CoherentZThreshold.F2Vec N, CoherentZThreshold.character (ξ + η) y = CoherentZThreshold.character ξ y * CoherentZThreshold.character η y := by
    intro ξ η y; unfold CoherentZThreshold.character; rw [add_dotProduct, sgn_add]
  have char_add2 : ∀ ξ y z : CoherentZThreshold.F2Vec N, CoherentZThreshold.character ξ (y + z) = CoherentZThreshold.character ξ y * CoherentZThreshold.character ξ z := by
    intro ξ y z; unfold CoherentZThreshold.character; rw [dotProduct_add, sgn_add]
  have char_comm : ∀ ξ y : CoherentZThreshold.F2Vec N, CoherentZThreshold.character ξ y = CoherentZThreshold.character y ξ := by
    intro ξ y; unfold CoherentZThreshold.character; rw [dotProduct_comm]
  have orth : ∀ a : CoherentZThreshold.F2Vec N, ∑ y : CoherentZThreshold.F2Vec N, CoherentZThreshold.character a y = if a = 0 then (2:ℂ) ^ N else 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp [CoherentZThreshold.character, CoherentZThreshold.sgn, dotProduct]
    · rw [if_neg ha]
      obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
        by_contra hc; push Not at hc; exact ha (funext hc)
      have hj1 : a j = 1 := by
        have : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
        exact this _ hj
      have key : ∀ y, CoherentZThreshold.character a (y + Pi.single j 1) = - CoherentZThreshold.character a y := by
        intro y
        rw [char_add2]
        have : CoherentZThreshold.character a (Pi.single j 1) = -1 := by
          unfold CoherentZThreshold.character CoherentZThreshold.sgn
          rw [dotProduct_single, hj1]; simp
        rw [this]; ring
      have hs : ∑ y : CoherentZThreshold.F2Vec N, CoherentZThreshold.character a y = ∑ y : CoherentZThreshold.F2Vec N, CoherentZThreshold.character a (y + Pi.single j 1) :=
        (Fintype.sum_equiv (Equiv.addRight (Pi.single j 1)) _ _ (fun y => rfl)).symm
      simp_rw [key, Finset.sum_neg_distrib] at hs
      have : (2:ℂ) * ∑ y : CoherentZThreshold.F2Vec N, CoherentZThreshold.character a y = 0 := by linear_combination hs
      simpa using this
  have four_char : ∀ a ξ : CoherentZThreshold.F2Vec N, CoherentZThreshold.fourier (CoherentZThreshold.character a) ξ = if ξ = a then 1 else 0 := by
    intro a ξ
    have : ∀ y, CoherentZThreshold.character ξ y * CoherentZThreshold.character a y = CoherentZThreshold.character (ξ + a) y := fun y => (char_add _ _ _).symm
    unfold CoherentZThreshold.fourier
    simp_rw [this]
    rw [orth]
    have e : (ξ + a = 0) ↔ ξ = a := by
      constructor
      · intro h0
        funext i
        have := congrFun h0 i
        simp at this
        have h2 : ∀ s t : ZMod 2, s + t = 0 → s = t := by decide
        exact h2 _ _ this
      · intro h0; subst h0; funext i; simp; exact (by decide : ∀ s : ZMod 2, s + s = 0) _
    by_cases hξ : ξ = a
    · rw [if_pos (e.2 hξ), if_pos hξ]
      have : (2:ℂ)^N ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp
    · rw [if_neg (fun h' => hξ (e.1 h')), if_neg hξ]; simp
  have inv : ∀ f : CoherentZThreshold.F2Vec N → ℂ, ∀ x, f x = ∑ ξ, CoherentZThreshold.fourier f ξ * CoherentZThreshold.character ξ x := by
    intro f x
    unfold CoherentZThreshold.fourier
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ y : CoherentZThreshold.F2Vec N, ∑ ξ : CoherentZThreshold.F2Vec N, ((2:ℂ) ^ N)⁻¹ * (CoherentZThreshold.character ξ y * f y) * CoherentZThreshold.character ξ x
        = ((2:ℂ) ^ N)⁻¹ * f y * (if y + x = 0 then (2:ℂ)^N else 0) := by
      intro y
      rw [← orth (y + x)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [char_add, ← char_comm ξ y, ← char_comm ξ x]; ring
    simp_rw [this]
    have e : ∀ y : CoherentZThreshold.F2Vec N, (y + x = 0) ↔ y = x := by
      intro y
      constructor
      · intro h0
        funext i
        have := congrFun h0 i
        simp at this
        have h2 : ∀ s t : ZMod 2, s + t = 0 → s = t := by decide
        exact h2 _ _ this
      · intro h0; subst h0; funext i; simp; exact (by decide : ∀ s : ZMod 2, s + s = 0) _
    simp_rw [e]
    have : (2:ℂ)^N ≠ 0 := pow_ne_zero _ two_ne_zero
    simp [Finset.sum_ite_eq', this]
    field_simp
  -- submultiplicativity
  have mul_le : ∀ f g : CoherentZThreshold.F2Vec N → ℂ,
      CoherentZThreshold.fourierOneNorm (fun x => f x * g x) ≤ CoherentZThreshold.fourierOneNorm f * CoherentZThreshold.fourierOneNorm g := by
    intro f g
    have hprod : ∀ x, f x * g x = ∑ p : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N,
        (CoherentZThreshold.fourier f p.1 * CoherentZThreshold.fourier g p.2) * CoherentZThreshold.character (p.1 + p.2) x := by
      intro x
      rw [inv f x, inv g x, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [char_add]; ring
    have hf : ∀ ξ, CoherentZThreshold.fourier (fun x => f x * g x) ξ = ∑ p : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N,
        (CoherentZThreshold.fourier f p.1 * CoherentZThreshold.fourier g p.2) * (if ξ = p.1 + p.2 then 1 else 0) := by
      intro ξ
      have : CoherentZThreshold.fourier (fun x => f x * g x) ξ = CoherentZThreshold.fourier (fun x => ∑ p : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N,
        (CoherentZThreshold.fourier f p.1 * CoherentZThreshold.fourier g p.2) * CoherentZThreshold.character (p.1 + p.2) x) ξ := by
        congr 1; funext x; exact hprod x
      rw [this]
      have lin : ∀ (c : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N → ℂ) (φ : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N → CoherentZThreshold.F2Vec N → ℂ),
          CoherentZThreshold.fourier (fun x => ∑ p, c p * φ p x) ξ = ∑ p, c p * CoherentZThreshold.fourier (φ p) ξ := by
        intro c φ
        unfold CoherentZThreshold.fourier
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [lin]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [four_char]
    unfold CoherentZThreshold.fourierOneNorm
    calc ∑ ξ, ‖CoherentZThreshold.fourier (fun x => f x * g x) ξ‖
        ≤ ∑ ξ, ∑ p : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N, ‖CoherentZThreshold.fourier f p.1‖ * ‖CoherentZThreshold.fourier g p.2‖ * (if ξ = p.1 + p.2 then 1 else 0) := by
          refine Finset.sum_le_sum fun ξ _ => ?_
          rw [hf]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          rw [norm_mul, norm_mul]
          split_ifs <;> simp
      _ = ∑ p : CoherentZThreshold.F2Vec N × CoherentZThreshold.F2Vec N, ‖CoherentZThreshold.fourier f p.1‖ * ‖CoherentZThreshold.fourier g p.2‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.mul_sum]; simp
      _ = _ := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact ⟨four_char, mul_le⟩

theorem czt_fourier_mul (N : ℕ) (c : ℂ) (f : CoherentZThreshold.F2Vec N → ℂ) (ξ : CoherentZThreshold.F2Vec N) :
    CoherentZThreshold.fourier (fun x => c * f x) ξ = c * CoherentZThreshold.fourier f ξ := by
  unfold CoherentZThreshold.fourier
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem czt_fourier_add (N : ℕ) (f g : CoherentZThreshold.F2Vec N → ℂ) (ξ : CoherentZThreshold.F2Vec N) :
    CoherentZThreshold.fourier (fun x => f x + g x) ξ = CoherentZThreshold.fourier f ξ + CoherentZThreshold.fourier g ξ := by
  unfold CoherentZThreshold.fourier
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

theorem czt_norm_mul (N : ℕ) (c : ℂ) (f : CoherentZThreshold.F2Vec N → ℂ) :
    CoherentZThreshold.fourierOneNorm (fun x => c * f x) = ‖c‖ * CoherentZThreshold.fourierOneNorm f := by
  unfold CoherentZThreshold.fourierOneNorm
  simp_rw [czt_fourier_mul, norm_mul]
  rw [Finset.mul_sum]

theorem czt_norm_add (N : ℕ) (f g : CoherentZThreshold.F2Vec N → ℂ) :
    CoherentZThreshold.fourierOneNorm (fun x => f x + g x) ≤ CoherentZThreshold.fourierOneNorm f + CoherentZThreshold.fourierOneNorm g := by
  unfold CoherentZThreshold.fourierOneNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ξ _ => ?_
  rw [czt_fourier_add]
  exact norm_add_le _ _

theorem czt_norm_char (N : ℕ) (a : CoherentZThreshold.F2Vec N) :
    CoherentZThreshold.fourierOneNorm (CoherentZThreshold.character a) = 1 := by
  unfold CoherentZThreshold.fourierOneNorm
  simp_rw [(czt_tools N).1 a]
  simp [apply_ite]

theorem czt_norm_one (N : ℕ) :
    CoherentZThreshold.fourierOneNorm (fun _ : CoherentZThreshold.F2Vec N => (1 : ℂ)) = 1 := by
  have : (fun _ : CoherentZThreshold.F2Vec N => (1 : ℂ)) = CoherentZThreshold.character 0 := by
    funext y; simp [CoherentZThreshold.character, CoherentZThreshold.sgn]
  rw [this]; exact czt_norm_char N 0

theorem czt_norm_sgn (t : ZMod 2) : ‖CoherentZThreshold.sgn t‖ = 1 := by
  unfold CoherentZThreshold.sgn; split_ifs <;> simp

theorem czt_prod_le (N : ℕ) {ι : Type*} (f : ι → CoherentZThreshold.F2Vec N → ℂ) (s : Finset ι) :
    CoherentZThreshold.fourierOneNorm (fun x => ∏ j ∈ s, f j x) ≤ ∏ j ∈ s, CoherentZThreshold.fourierOneNorm (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [czt_norm_one]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    refine ((czt_tools N).2 _ _).trans ?_
    exact mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem czt_sgn_add (a b : ZMod 2) : CoherentZThreshold.sgn (a + b) = CoherentZThreshold.sgn a * CoherentZThreshold.sgn b := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> simp [CoherentZThreshold.sgn, h11, h10]

theorem czt_ind_aux (a b : ZMod 2) :
    (((if a + b = 0 then 1 else 0 : ℕ)) : ℂ) = 1/2 + ((1/2 : ℂ) * CoherentZThreshold.sgn a) * CoherentZThreshold.sgn b := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> simp [CoherentZThreshold.sgn, h11, h10] <;> norm_num

theorem czt_Iind_norm {n mX mZ k : ℕ} (C : CoherentZThreshold.CSSCode n mX mZ k) (μ : CoherentZThreshold.F2Vec k) (j : Fin n) :
    CoherentZThreshold.fourierOneNorm (fun x => (CoherentZThreshold.Iind C μ j x : ℂ)) ≤ 1 := by
  set a := (μ ᵥ* C.OX) j
  set c : CoherentZThreshold.F2Vec mX := fun i => C.HX i j
  have h : (fun x => (CoherentZThreshold.Iind C μ j x : ℂ)) =
      fun x => (1/2 : ℂ) * (fun _ => (1:ℂ)) x + ((1/2 : ℂ) * CoherentZThreshold.sgn a) * CoherentZThreshold.character c x := by
    funext x
    have ht : (μ ᵥ* C.OX + x ᵥ* C.HX) j = a + c ⬝ᵥ x := by
      rw [Pi.add_apply, dotProduct_comm]; rfl
    unfold CoherentZThreshold.Iind CoherentZThreshold.character
    rw [ht]
    beta_reduce
    rw [mul_one]
    exact czt_ind_aux _ _
  rw [h]
  refine (czt_norm_add mX _ _).trans ?_
  rw [czt_norm_mul, czt_norm_mul, czt_norm_one, czt_norm_char, norm_mul, czt_norm_sgn]
  norm_num

theorem czt_main {n mX mZ k : ℕ} (C : CoherentZThreshold.CSSCode n mX mZ k) (θ : Fin n → ℝ) :
    (∀ (μ : CoherentZThreshold.F2Vec k) (j : Fin n), CoherentZThreshold.fourierOneNorm (fun x => (CoherentZThreshold.Iind C μ j x : ℂ)) ≤ 1) ∧
    (∀ (α μ : CoherentZThreshold.F2Vec k) (γ : Finset (Fin n)),
      CoherentZThreshold.fourierOneNorm (CoherentZThreshold.activity C θ α μ γ) ≤
          ∏ j ∈ γ, |Real.tan (2 * θ j)| * CoherentZThreshold.fourierOneNorm (fun x => (CoherentZThreshold.Iind C μ j x : ℂ)) ∧
        ∏ j ∈ γ, |Real.tan (2 * θ j)| * CoherentZThreshold.fourierOneNorm (fun x => (CoherentZThreshold.Iind C μ j x : ℂ)) ≤
          CoherentZThreshold.deltaMax θ ^ γ.card) := by
  refine ⟨czt_Iind_norm C, fun α μ γ => ⟨?_, ?_⟩⟩
  · have := czt_prod_le mX (fun j x => Complex.I * (Real.tan (2 * θ j) : ℂ) * CoherentZThreshold.sgn ((α ᵥ* C.OX) j) * (CoherentZThreshold.Iind C μ j x : ℂ)) γ
    refine this.trans (le_of_eq ?_)
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [czt_norm_mul, norm_mul, norm_mul, czt_norm_sgn, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    simp
  · calc ∏ j ∈ γ, |Real.tan (2 * θ j)| * CoherentZThreshold.fourierOneNorm (fun x => (CoherentZThreshold.Iind C μ j x : ℂ))
        ≤ ∏ _j ∈ γ, CoherentZThreshold.deltaMax θ := by
          refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
          · exact mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          · have h1 : |Real.tan (2 * θ j)| ≤ CoherentZThreshold.deltaMax θ :=
              le_ciSup (f := fun j : Fin n => |Real.tan (2 * θ j)|) (Set.finite_range _).bddAbove j
            have h2 := czt_Iind_norm C μ j
            calc _ ≤ |Real.tan (2 * θ j)| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
              _ ≤ _ := by rw [mul_one]; exact h1
      _ = _ := Finset.prod_const _

theorem solution {n mX mZ k : ℕ} (C : CoherentZThreshold.CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    (∀ (μ : CoherentZThreshold.F2Vec k) (j : Fin n), CoherentZThreshold.fourierOneNorm (fun x => (CoherentZThreshold.Iind C μ j x : ℂ)) ≤ 1) ∧
    (∀ (α μ : CoherentZThreshold.F2Vec k) (γ : Finset (Fin n)),
      CoherentZThreshold.fourierOneNorm (CoherentZThreshold.activity C θ α μ γ) ≤
          ∏ j ∈ γ, |Real.tan (2 * θ j)| * CoherentZThreshold.fourierOneNorm (fun x => (CoherentZThreshold.Iind C μ j x : ℂ)) ∧
        ∏ j ∈ γ, |Real.tan (2 * θ j)| * CoherentZThreshold.fourierOneNorm (fun x => (CoherentZThreshold.Iind C μ j x : ℂ)) ≤
          CoherentZThreshold.deltaMax θ ^ γ.card) :=
  czt_main C θ
