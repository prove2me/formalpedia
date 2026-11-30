-- Prove2me | solution 1 for BourgainUnion.Euclidean.Route.extension_compactness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:29.976427+00:00
-- url     : https://prove2.me/submissions/ab91caf3-0dff-435f-9466-29082eaadbbb

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section
open BourgainUnion.Euclidean

lemma cpt_rpow_two (x : ℝ) : ‖x‖ ^ ((2 : ℝ≥0∞).toReal) = x ^ 2 := by
  rw [show ((2 : ℝ≥0∞).toReal) = (2:ℝ) by norm_num, Real.rpow_two, Real.norm_eq_abs, sq_abs]

lemma cpt_sum_sq_le (v : H2) (s : Finset ℕ) : ∑ n ∈ s, (v n) ^ 2 ≤ ‖v‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) v s
  simp only [cpt_rpow_two] at h
  rw [show ((2 : ℝ≥0∞).toReal) = (2:ℝ) by norm_num, Real.rpow_two] at h
  exact h

lemma cpt_memℓp (u : ℕ → ℝ) (C : ℝ) (h : ∀ s : Finset ℕ, ∑ n ∈ s, (u n) ^ 2 ≤ C) :
    Memℓp u 2 := by
  refine memℓp_gen' (C := C) (fun s => ?_)
  simp only [cpt_rpow_two]
  exact h s

lemma cpt_norm_le (v : H2) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ s : Finset ℕ, ∑ n ∈ s, (v n) ^ 2 ≤ C ^ 2) : ‖v‖ ≤ C := by
  refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) hC (fun s => ?_)
  simp only [cpt_rpow_two]
  rw [show ((2 : ℝ≥0∞).toReal) = (2:ℝ) by norm_num, Real.rpow_two]
  exact h s

theorem solution {X : Type*} [PseudoMetricSpace X] (A : Set X) (hA : A.Nonempty)
    (f : X → H2) (c : X → X → ℝ)
    (hfin : ∀ S : Finset X, ∃ F : X → H2, Set.EqOn F f (A ∩ ↑S) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ c x y) :
    ∃ F : X → H2, Set.EqOn F f A ∧ ∀ x y, dist (F x) (F y) ≤ c x y := by
  classical
  obtain ⟨a0, ha0⟩ := hA
  -- nonnegativity of `c`
  have hc : ∀ x y, 0 ≤ c x y := by
    intro x y
    obtain ⟨F, -, hF⟩ := hfin {x, y}
    exact le_trans dist_nonneg (hF x (by simp) y (by simp))
  -- the compact box
  let R : X → ℝ := fun x => ‖f a0‖ + c x a0
  let Z := X → ℕ → ℝ
  let K : Set Z := Set.pi Set.univ (fun x => Set.pi Set.univ (fun _ => Set.Icc (-R x) (R x)))
  have hKc : IsCompact K :=
    isCompact_univ_pi (fun x => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hKcl : IsClosed K :=
    isClosed_set_pi (fun x _ => isClosed_set_pi (fun _ _ => isClosed_Icc))
  let pairC : X → X → Set Z := fun x y =>
    ⋂ s : Finset ℕ, {g | ∑ n ∈ s, (g x n - g y n) ^ 2 ≤ (c x y) ^ 2}
  have hpair : ∀ x y, IsClosed (pairC x y) := by
    intro x y
    exact isClosed_iInter (fun s => isClosed_le (by fun_prop) continuous_const)
  let eqC : X → Set Z := fun x => {g | g x = fun n => f x n}
  have heqC : ∀ x, IsClosed (eqC x) := fun x => isClosed_eq (continuous_apply x) continuous_const
  let C : Finset X → Set Z := fun S =>
    K ∩ (⋂ x ∈ S, ⋂ y ∈ S, pairC x y) ∩ (⋂ x ∈ S, ⋂ (_ : x ∈ A), eqC x)
  have hCcl : ∀ S, IsClosed (C S) := by
    intro S
    refine (hKcl.inter ?_).inter ?_
    · exact isClosed_biInter (fun x _ => isClosed_biInter (fun y _ => hpair x y))
    · exact isClosed_biInter (fun x _ => isClosed_iInter (fun _ => heqC x))
  have hCc : ∀ S, IsCompact (C S) := fun S =>
    hKc.of_isClosed_subset (hCcl S) (fun g hg => hg.1.1)
  have hCmono : ∀ S T : Finset X, S ⊆ T → C T ⊆ C S := by
    intro S T hST g hg
    simp only [C, Set.mem_inter_iff, Set.mem_iInter] at hg ⊢
    exact ⟨⟨hg.1.1, fun x hx y hy => hg.1.2 x (hST hx) y (hST hy)⟩,
      fun x hx hxA => hg.2 x (hST hx) hxA⟩
  have hCdir : Directed (· ⊇ ·) C := by
    intro S T
    exact ⟨S ∪ T, hCmono S _ Finset.subset_union_left, hCmono T _ Finset.subset_union_right⟩
  have hCne : ∀ S, (C S).Nonempty := by
    intro S
    obtain ⟨F0, hF0eq, hF0⟩ := hfin (insert a0 S)
    have hF0a0 : F0 a0 = f a0 := hF0eq ⟨ha0, Finset.mem_insert_self _ _⟩
    let g : Z := fun x => if x ∈ insert a0 S then (fun n => F0 x n) else (fun n => f a0 n)
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · intro x _ n _
      have hR : ‖f a0‖ ≤ R x := by simp only [R]; linarith [hc x a0]
      by_cases hx : x ∈ insert a0 S
      · simp only [g, if_pos hx]
        have h1 : ‖F0 x n‖ ≤ ‖F0 x‖ := lp.norm_apply_le_norm (by norm_num) (F0 x) n
        have h2 : ‖F0 x‖ ≤ ‖F0 a0‖ + ‖F0 x - F0 a0‖ := norm_le_insert' _ _
        have h3 : ‖F0 x - F0 a0‖ ≤ c x a0 := by
          rw [← dist_eq_norm]; exact hF0 x hx a0 (Finset.mem_insert_self _ _)
        rw [hF0a0] at h2 h3
        have : |F0 x n| ≤ R x := by
          rw [← Real.norm_eq_abs]; simp only [R]; linarith
        exact abs_le.mp this
      · simp only [g, if_neg hx]
        have h1 : ‖f a0 n‖ ≤ ‖f a0‖ := lp.norm_apply_le_norm (by norm_num) (f a0) n
        have : |f a0 n| ≤ R x := by rw [← Real.norm_eq_abs]; linarith
        exact abs_le.mp this
    · simp only [pairC, Set.mem_iInter, Set.mem_ofPred_eq]
      intro x hx y hy s
      have hx' : x ∈ insert a0 S := Finset.mem_insert_of_mem hx
      have hy' : y ∈ insert a0 S := Finset.mem_insert_of_mem hy
      simp only [g, if_pos hx', if_pos hy']
      have h1 := cpt_sum_sq_le (F0 x - F0 y) s
      simp only [lp.coeFn_sub, Pi.sub_apply] at h1
      have h2 : ‖F0 x - F0 y‖ ≤ c x y := by rw [← dist_eq_norm]; exact hF0 x hx' y hy'
      have h3 : ‖F0 x - F0 y‖ ^ 2 ≤ c x y ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith
    · simp only [Set.mem_iInter]
      intro x hx hxA
      have hx' : x ∈ insert a0 S := Finset.mem_insert_of_mem hx
      simp only [eqC, Set.mem_ofPred_eq, g, if_pos hx']
      rw [hF0eq ⟨hxA, by simpa using hx'⟩]
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hCdir hCne hCc hCcl
  simp only [Set.mem_iInter] at hg
  -- extract information
  have hgpair : ∀ x y (s : Finset ℕ), ∑ n ∈ s, (g x n - g y n) ^ 2 ≤ (c x y) ^ 2 := by
    intro x y s
    have h := (hg {x, y}).1.2
    simp only [pairC, Set.mem_iInter, Set.mem_ofPred_eq] at h
    exact h x (by simp) y (by simp) s
  have hgeq : ∀ x ∈ A, g x = fun n => f x n := by
    intro x hxA
    have h := (hg {x}).2
    simp only [Set.mem_iInter] at h
    exact h x (by simp) hxA
  have hga0 : g a0 = fun n => f a0 n := hgeq a0 ha0
  -- build the lp elements
  have hmem : ∀ x, Memℓp (g x) 2 := by
    intro x
    have h1 : Memℓp (fun n => g x n - g a0 n) 2 :=
      cpt_memℓp _ _ (fun s => hgpair x a0 s)
    have h2 : Memℓp (g a0) 2 := by rw [hga0]; exact (f a0).2
    have := h1.add h2
    convert this using 1
    funext n; simp
  let F : X → H2 := fun x => ⟨g x, hmem x⟩
  refine ⟨F, ?_, ?_⟩
  · intro x hxA
    apply lp.ext
    funext n
    show g x n = f x n
    rw [hgeq x hxA]
  · intro x y
    rw [dist_eq_norm]
    refine cpt_norm_le _ _ (hc x y) (fun s => ?_)
    simp only [lp.coeFn_sub, Pi.sub_apply]
    exact hgpair x y s
