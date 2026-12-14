-- Prove2me | solution 1 for ApproxQCA1D.lemma_6_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:20:16.553386+00:00
-- url     : https://prove2.me/submissions/0689cd78-8651-4954-9264-9677d1c63587

import Mathlib
import Definitions.hex_fd.hex_4c.Def_ApproxQCA1D_ApproxAlg

open scoped Matrix.Norms.L2Operator

open ApproxQCA1D

open Filter Topology


namespace P2M_2818217a

theorem round_aux {A : Type*} [NormedRing A] [CompleteSpace A] (F : A) (ε : ℝ)
    (h : ‖F - F * F‖ ≤ ε) (hε : ε ≤ 1 / 8) (S : Set A) (hS : IsClosed S) (hFS : F ∈ S)
    (hSf : ∀ G ∈ S, G + (G - G * G) * G + (G - G * G) * G - (G - G * G) ∈ S) :
    ∃ Q : A, Q * Q = Q ∧ ‖F - Q‖ ≤ 8 * ε * (‖F‖ + 1) ∧ Q ∈ S := by
  set f : A → A := fun G => G + (G - G * G) * G + (G - G * G) * G - (G - G * G) with hf
  set u : ℕ → A := fun n => f^[n] F with hu
  have hu0 : u 0 = F := rfl
  have husucc : ∀ n, u (n + 1) = f (u n) := fun n => Function.iterate_succ_apply' f n F
  have key : ∀ G : A, f G - f G * f G =
      3 • ((G - G * G) * (G - G * G)) + 4 • ((G - G * G) * (G - G * G) * (G - G * G)) := by
    intro G
    simp only [hf]
    noncomm_ring
  have hstep : ∀ G : A, f G - G = (G - G * G) * G + (G - G * G) * G - (G - G * G) := by
    intro G
    simp only [hf]
    abel
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans h
  -- the defect bound
  have hd_le : ∀ n, ‖u n - u n * u n‖ ≤ ε / 2 ^ n := by
    intro n
    induction n with
    | zero => simpa [hu0] using h
    | succ n ih =>
      set D := u n - u n * u n with hD
      have hD0 : 0 ≤ ‖D‖ := norm_nonneg _
      have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hD8 : ‖D‖ ≤ 1 / 8 := by
        refine ih.trans ?_
        calc ε / 2 ^ n ≤ ε / 1 := by gcongr
          _ ≤ 1 / 8 := by simpa using hε
      have h1 : ‖u (n + 1) - u (n + 1) * u (n + 1)‖ ≤ 3 * (‖D‖ * ‖D‖) + 4 * (‖D‖ * ‖D‖ * ‖D‖) := by
        rw [husucc, key]
        calc ‖3 • (D * D) + 4 • (D * D * D)‖ ≤ ‖3 • (D * D)‖ + ‖4 • (D * D * D)‖ :=
              norm_add_le _ _
          _ ≤ 3 * ‖D * D‖ + 4 * ‖D * D * D‖ := by
              gcongr
              · exact norm_nsmul_le
              · exact norm_nsmul_le
          _ ≤ 3 * (‖D‖ * ‖D‖) + 4 * (‖D‖ * ‖D‖ * ‖D‖) := by
              gcongr
              · exact norm_mul_le _ _
              · exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      calc ‖u (n + 1) - u (n + 1) * u (n + 1)‖
          ≤ 3 * (‖D‖ * ‖D‖) + 4 * (‖D‖ * ‖D‖ * ‖D‖) := h1
        _ ≤ ‖D‖ / 2 := by nlinarith [mul_nonneg hD0 hD0]
        _ ≤ ε / 2 ^ n / 2 := by linarith
        _ = ε / 2 ^ (n + 1) := by rw [pow_succ]; ring
  -- the step bound
  have hstep_le : ∀ n, ‖u (n + 1) - u n‖ ≤ ‖u n - u n * u n‖ * (2 * ‖u n‖ + 1) := by
    intro n
    rw [husucc, hstep]
    set D := u n - u n * u n
    calc ‖D * u n + D * u n - D‖ ≤ ‖D * u n‖ + ‖D * u n‖ + ‖D‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖D‖ * ‖u n‖ + ‖D‖ * ‖u n‖ + ‖D‖ := by
          gcongr <;> exact norm_mul_le _ _
      _ = ‖D‖ * (2 * ‖u n‖ + 1) := by ring
  -- the norm bound
  have hnorm : ∀ n, 2 * ‖u n‖ + 1 ≤ (2 * ‖F‖ + 1) * (1 + 8 * ε - 8 * (ε / 2 ^ n)) := by
    intro n
    induction n with
    | zero => simp [hu0]
    | succ n ih =>
      have hs0 : 0 ≤ ε / 2 ^ n := by positivity
      have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hsε : ε / 2 ^ n ≤ ε := by
        calc ε / 2 ^ n ≤ ε / 1 := by gcongr
          _ = ε := by simp
      have hA : 0 ≤ 2 * ‖F‖ + 1 := by positivity
      have hun : ‖u (n + 1)‖ ≤ ‖u n‖ + ‖u n - u n * u n‖ * (2 * ‖u n‖ + 1) := by
        calc ‖u (n + 1)‖ = ‖u n + (u (n + 1) - u n)‖ := by congr 1; abel
          _ ≤ ‖u n‖ + ‖u (n + 1) - u n‖ := norm_add_le _ _
          _ ≤ _ := by gcongr; exact hstep_le n
      have hd := hd_le n
      have hd0 : 0 ≤ ‖u n - u n * u n‖ := norm_nonneg _
      have hun0 : 0 ≤ ‖u n‖ := norm_nonneg _
      have e1 : 2 * ‖u (n + 1)‖ + 1 ≤ (2 * ‖u n‖ + 1) * (1 + 2 * (ε / 2 ^ n)) := by
        nlinarith
      have e2 : (1 + 8 * ε - 8 * (ε / 2 ^ n)) * (1 + 2 * (ε / 2 ^ n)) ≤
          1 + 8 * ε - 8 * (ε / 2 ^ (n + 1)) := by
        have : ε / 2 ^ (n + 1) = ε / 2 ^ n / 2 := by rw [pow_succ]; ring
        rw [this]
        nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 1 - 8 * (ε - ε / 2 ^ n))]
      have hP : 0 ≤ 1 + 2 * (ε / 2 ^ n) := by positivity
      calc 2 * ‖u (n + 1)‖ + 1 ≤ (2 * ‖u n‖ + 1) * (1 + 2 * (ε / 2 ^ n)) := e1
        _ ≤ (2 * ‖F‖ + 1) * (1 + 8 * ε - 8 * (ε / 2 ^ n)) * (1 + 2 * (ε / 2 ^ n)) := by
            gcongr
        _ = (2 * ‖F‖ + 1) * ((1 + 8 * ε - 8 * (ε / 2 ^ n)) * (1 + 2 * (ε / 2 ^ n))) := by ring
        _ ≤ (2 * ‖F‖ + 1) * (1 + 8 * ε - 8 * (ε / 2 ^ (n + 1))) := by gcongr
  -- geometric bound for the steps
  have hgeom : ∀ n, dist (u n) (u (n + 1)) ≤ 4 * ε * (2 * ‖F‖ + 1) / 2 / 2 ^ n := by
    intro n
    rw [dist_comm, dist_eq_norm]
    have hs0 : 0 ≤ ε / 2 ^ n := by positivity
    have hA : 0 ≤ 2 * ‖F‖ + 1 := by positivity
    have hd0 : 0 ≤ ‖u n - u n * u n‖ := norm_nonneg _
    have hun0 : 0 ≤ ‖u n‖ := norm_nonneg _
    calc ‖u (n + 1) - u n‖ ≤ ‖u n - u n * u n‖ * (2 * ‖u n‖ + 1) := hstep_le n
      _ ≤ (ε / 2 ^ n) * ((2 * ‖F‖ + 1) * (1 + 8 * ε - 8 * (ε / 2 ^ n))) := by
          gcongr
          · exact hd_le n
          · exact hnorm n
      _ ≤ (ε / 2 ^ n) * ((2 * ‖F‖ + 1) * 2) := by
          gcongr
          nlinarith
      _ = 4 * ε * (2 * ‖F‖ + 1) / 2 / 2 ^ n := by ring
  obtain ⟨Q, hQ⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hgeom)
  refine ⟨Q, ?_, ?_, ?_⟩
  · -- idempotent
    have hcont : Continuous fun G : A => G - G * G := continuous_id.sub (continuous_id.mul continuous_id)
    have h1 : Tendsto (fun n => u n - u n * u n) atTop (𝓝 (Q - Q * Q)) :=
      (hcont.tendsto Q).comp hQ
    have h2 : Tendsto (fun n => u n - u n * u n) atTop (𝓝 0) := by
      refine squeeze_zero_norm hd_le ?_
      have : Tendsto (fun n : ℕ => ε * (1 / 2) ^ n) atTop (𝓝 (ε * 0)) :=
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      simpa [div_eq_mul_inv] using this
    have := tendsto_nhds_unique h1 h2
    exact (sub_eq_zero.mp this).symm
  · have := dist_le_of_le_geometric_two_of_tendsto₀ hgeom hQ
    rw [dist_eq_norm, hu0] at this
    nlinarith [norm_nonneg F]
  · have hmem : ∀ n, u n ∈ S := by
      intro n
      induction n with
      | zero => exact hFS
      | succ n ih => rw [husucc]; exact hSf _ ih
    exact hS.mem_of_tendsto hQ (Eventually.of_forall hmem)

end P2M_2818217a

namespace P2M_2818217a

/-- entry evaluation functional `G ↦ (G y) i j` -/
def evalL {ι : Type} [Fintype ι] [DecidableEq ι] (y : Matrix ι ι ℂ) (i j : ι) :
    Module.End ℂ (Matrix ι ι ℂ) →ₗ[ℂ] ℂ where
  toFun G := G y i j
  map_add' G H := by simp
  map_smul' c G := by simp

theorem evalL_apply {ι : Type} [Fintype ι] [DecidableEq ι] (y : Matrix ι ι ℂ) (i j : ι)
    (G : Module.End ℂ (Matrix ι ι ℂ)) : evalL y i j G = G y i j := rfl

end P2M_2818217a

open P2M_2818217a in
theorem solution : ∃ c : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : Module.End ℂ (Matrix ι ι ℂ) → ℝ), IsSubmultNorm N →
    ∀ (F : Module.End ℂ (Matrix ι ι ℂ)) (ε : ℝ), N (F - F * F) ≤ ε → ε ≤ 1 / 8 →
    ∃ Q : Module.End ℂ (Matrix ι ι ℂ), Q * Q = Q ∧ N (F - Q) ≤ c * ε * (N F + 1) ∧
      ((∀ x, F (star x) = star (F x)) → ∀ x, Q (star x) = star (Q x)) := by
  refine ⟨8, ?_⟩
  intro ι _ _ N hN F ε hF hε
  -- algebraic facts, stated with the standard instances
  have hN0 : N 0 = 0 := by
    have := hN.smul 0 0
    simpa using this
  have hNneg : ∀ T, N (-T) = N T := by
    intro T
    have h1 : -T = (-1 : ℂ) • T := (neg_one_smul ℂ T).symm
    rw [h1, hN.smul]
    simp
  have hNnonneg : ∀ T, 0 ≤ N T := by
    intro T
    have h1 := hN.add_le T (-T)
    rw [add_neg_cancel, hN0, hNneg] at h1
    linarith
  -- the star-compatible maps
  set S : Set (Module.End ℂ (Matrix ι ι ℂ)) := {G | ∀ x, G (star x) = star (G x)} with hSdef
  have hSf : ∀ G ∈ S, G + (G - G * G) * G + (G - G * G) * G - (G - G * G) ∈ S := by
    intro G hG x
    have hG' : ∀ y, G (star y) = star (G y) := hG
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, hG', star_add,
      star_sub]
  -- the normed ring structure given by `N`
  letI : Norm (Module.End ℂ (Matrix ι ι ℂ)) := ⟨N⟩
  have core : NormedSpace.Core ℂ (Module.End ℂ (Matrix ι ι ℂ)) :=
    { norm_nonneg := hNnonneg
      norm_smul := hN.smul
      norm_triangle := hN.add_le
      norm_eq_zero_iff := fun T => ⟨hN.eq_zero T, fun h => h ▸ hN0⟩ }
  letI inst : NormedRing (Module.End ℂ (Matrix ι ι ℂ)) :=
    { NormedAddCommGroup.ofCore core,
      (inferInstance : Ring (Module.End ℂ (Matrix ι ι ℂ))) with
      norm_mul_le := hN.mul_le }
  letI : NormedSpace ℂ (Module.End ℂ (Matrix ι ι ℂ)) :=
    { (inferInstance : Module ℂ (Module.End ℂ (Matrix ι ι ℂ))) with
      norm_smul_le := fun c x => (hN.smul c x).le }
  haveI : FiniteDimensional ℂ (Module.End ℂ (Matrix ι ι ℂ)) := inferInstance
  haveI : CompleteSpace (Module.End ℂ (Matrix ι ι ℂ)) := FiniteDimensional.complete ℂ _
  have hS : IsClosed S := by
    have hSeq : S = ⋂ x : Matrix ι ι ℂ, ⋂ i : ι, ⋂ j : ι,
        {G : Module.End ℂ (Matrix ι ι ℂ) | evalL (star x) i j G = star (evalL x j i G)} := by
      ext G
      simp only [hSdef, Set.mem_setOf_eq, Set.mem_iInter, evalL_apply]
      constructor
      · intro h x i j
        rw [h x, Matrix.star_apply]
      · intro h x
        ext i j
        rw [h x i j, Matrix.star_apply]
    rw [hSeq]
    refine isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun j => ?_
    apply isClosed_eq
    · exact (evalL (star x) i j).continuous_of_finiteDimensional
    · exact continuous_star.comp (evalL x j i).continuous_of_finiteDimensional
  by_cases hFst : ∀ x, F (star x) = star (F x)
  · obtain ⟨Q, hQ1, hQ2, hQ3⟩ := round_aux F ε hF hε S hS hFst hSf
    exact ⟨Q, hQ1, hQ2, fun _ => hQ3⟩
  · obtain ⟨Q, hQ1, hQ2, -⟩ := round_aux F ε hF hε Set.univ isClosed_univ (Set.mem_univ _)
      (fun _ _ => Set.mem_univ _)
    exact ⟨Q, hQ1, hQ2, fun h => absurd h hFst⟩
