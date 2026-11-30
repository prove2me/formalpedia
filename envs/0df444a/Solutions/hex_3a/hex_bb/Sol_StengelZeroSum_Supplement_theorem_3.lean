-- Prove2me | solution 1 for StengelZeroSum.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:51:19.027064+00:00
-- url     : https://prove2.me/submissions/a3a90c52-0404-4e47-99a8-58238e4a9478

import Mathlib
open Matrix
open Filter Topology

theorem solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    (¬ ∃ y : Fin m → ℝ, 0 ≤ y ᵥ* A ∧ y ᵥ* A ≠ 0) ↔
      ∃ x : Fin n → ℝ, A *ᵥ x = 0 ∧ ∀ j, 0 < x j := by
  have key : (¬ ∃ x : Fin n → ℝ, A *ᵥ x = 0 ∧ ∀ j, 0 < x j) →
      ∃ y : Fin m → ℝ, 0 ≤ y ᵥ* A ∧ y ᵥ* A ≠ 0 := by
    intro hx
    classical
    -- shift parameter tending to `0`
    set c : ℕ → ℝ := fun k => 1 / ((k : ℝ) + (n : ℝ) + 1) with hc
    have hc_eq : ∀ k, c k = 1 / ((k : ℝ) + (n : ℝ) + 1) := fun k => rfl
    have hcpos : ∀ k, 0 < c k := by
      intro k
      rw [hc_eq k]
      apply one_div_pos.2
      have hk : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith
    have hnc_lt : ∀ k, (n : ℝ) * c k < 1 := by
      intro k
      have hden : (0 : ℝ) < (k : ℝ) + (n : ℝ) + 1 := by positivity
      rw [hc_eq k, mul_one_div, div_lt_one hden]
      have hk : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
      linarith
    -- the affine map whose image of the standard simplex is our compact convex set
    set ψ : ℕ → (Fin n → ℝ) → (Fin m → ℝ) := fun k y =>
      A.mulVecLin (c k • (1 : Fin n → ℝ) + (1 - (n : ℝ) * c k) • y) with hψ
    have hψ_apply : ∀ (k : ℕ) (y : Fin n → ℝ),
        ψ k y = A.mulVecLin (c k • (1 : Fin n → ℝ) + (1 - (n : ℝ) * c k) • y) :=
      fun k y => rfl
    set T : ℕ → Set (Fin m → ℝ) := fun k => ψ k '' stdSimplex ℝ (Fin n) with hT
    have hT_mem : ∀ (k : ℕ) (z : Fin m → ℝ),
        z ∈ T k ↔ ∃ y ∈ stdSimplex ℝ (Fin n), ψ k y = z := fun k z => Iff.rfl
    have hTconv : ∀ k, Convex ℝ (T k) := by
      intro k x hx y hy a b ha hb hab
      rw [hT_mem] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      rw [hT_mem]
      refine ⟨a • u + b • v, convex_stdSimplex ℝ (Fin n) hu hv ha hb hab, ?_⟩
      simp only [hψ_apply]
      have hvec : c k • (1 : Fin n → ℝ) + (1 - (n : ℝ) * c k) • (a • u + b • v)
          = a • (c k • (1 : Fin n → ℝ) + (1 - (n : ℝ) * c k) • u)
            + b • (c k • (1 : Fin n → ℝ) + (1 - (n : ℝ) * c k) • v) := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        have hb' : b = 1 - a := by linarith
        rw [hb']
        ring
      rw [hvec, map_add, map_smul, map_smul]
    have hTcompact : ∀ k, IsCompact (T k) := by
      intro k
      have hcont : Continuous (ψ k) := by
        rw [show ψ k = fun y => A.mulVecLin (c k • (1 : Fin n → ℝ) + (1 - (n : ℝ) * c k) • y)
          from rfl]
        exact (LinearMap.continuous_of_finiteDimensional A.mulVecLin).comp (by fun_prop)
      have h := (isCompact_stdSimplex ℝ (Fin n)).image hcont
      simpa only [hT] using h
    -- `0` is not in the image of the shifted simplex
    have h0T : ∀ k, (0 : Fin m → ℝ) ∉ T k := by
      intro k h0
      rw [hT_mem] at h0
      obtain ⟨y, hy, hy0⟩ := h0
      apply hx
      refine ⟨c k • (1 : Fin n → ℝ) + (1 - (n : ℝ) * c k) • y, ?_, ?_⟩
      · have hy0' : A.mulVecLin (c k • (1 : Fin n → ℝ) + (1 - (n : ℝ) * c k) • y) = 0 := by
          simpa only [hψ_apply] using hy0
        rw [Matrix.mulVecLin_apply] at hy0'
        exact hy0'
      · intro j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        have hyj : 0 ≤ y j := hy.1 j
        have h1 : 0 ≤ 1 - (n : ℝ) * c k := le_of_lt (sub_pos.2 (hnc_lt k))
        nlinarith [hcpos k]
    -- point/compact-convex separation at the origin
    have hsep : ∀ k, ∃ f : StrongDual ℝ (Fin m → ℝ), ∀ b ∈ T k, 0 < f b := by
      intro k
      obtain ⟨f, u, hf0, hfT⟩ :=
        geometric_hahn_banach_point_closed (hTconv k) (hTcompact k).isClosed (h0T k)
      refine ⟨f, fun b hb => ?_⟩
      have h1 : f 0 < u := hf0
      have h2 : u < f b := hfT b hb
      have hz : f 0 = 0 := map_zero f
      rw [hz] at h1
      linarith
    -- build candidate dual vectors
    have hU : ∀ k, ∃ U : Fin n → ℝ, U ∈ LinearMap.range A.vecMulLinear ∧ U ≠ 0 ∧
        ∀ j, 0 < c k * (∑ l, U l) + (1 - (n : ℝ) * c k) * U j := by
      intro k
      obtain ⟨f, hfpos⟩ := hsep k
      set Y : Fin m → ℝ := fun i => f (fun j => if i = j then 1 else 0) with hYdef
      have hY_apply : Y = fun i => f (fun j => if i = j then 1 else 0) := rfl
      have hY : ∀ w : Fin m → ℝ, f w = Y ⬝ᵥ w := by
        intro w
        have hpi := LinearMap.pi_apply_eq_sum_univ f.toLinearMap w
        rw [show f w = f.toLinearMap w from rfl, hpi, dotProduct]
        simp only [smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hshift : ∀ w : Fin n → ℝ, f (A.mulVecLin w) = (Y ᵥ* A) ⬝ᵥ w := by
        intro w
        rw [Matrix.mulVecLin_apply, hY, Matrix.dotProduct_mulVec]
      have hmemU : Y ᵥ* A ∈ LinearMap.range A.vecMulLinear := by
        rw [LinearMap.mem_range]
        exact ⟨Y, by rw [Matrix.vecMulLinear_apply]⟩
      refine ⟨Y ᵥ* A, hmemU, ?_, ?_⟩
      · intro hzero
        obtain ⟨y, hy⟩ : (stdSimplex ℝ (Fin n)).Nonempty :=
          ⟨Pi.single (⟨0, hn⟩ : Fin n) 1, single_mem_stdSimplex ℝ (⟨0, hn⟩ : Fin n)⟩
        have hmem : ψ k y ∈ T k := by
          rw [hT_mem]
          exact ⟨y, hy, rfl⟩
        have hpos := hfpos _ hmem
        rw [hψ_apply, hshift, hzero] at hpos
        simp at hpos
      · intro j
        have hmem : ψ k (Pi.single j 1) ∈ T k := by
          rw [hT_mem]
          exact ⟨Pi.single j 1, single_mem_stdSimplex ℝ j, rfl⟩
        have hpos := hfpos _ hmem
        rw [hψ_apply, hshift] at hpos
        have hval : (Y ᵥ* A) ⬝ᵥ
            (c k • (1 : Fin n → ℝ) + (1 - (n : ℝ) * c k) • (Pi.single j 1))
            = c k * (∑ l, (Y ᵥ* A) l) + (1 - (n : ℝ) * c k) * (Y ᵥ* A) j := by
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_one,
            dotProduct_single]
          ring
        rw [hval] at hpos
        exact hpos
    choose U hUmem hUne hUineq using hU
    -- normalize the candidate vectors to the unit sphere
    set û : ℕ → Fin n → ℝ := fun k => (‖U k‖)⁻¹ • U k with hû
    have hû_apply : ∀ k, û k = (‖U k‖)⁻¹ • U k := fun k => rfl
    have hûnorm : ∀ k, ‖û k‖ = 1 := by
      intro k
      have hn0 : 0 < ‖U k‖ := norm_pos_iff.2 (hUne k)
      rw [hû_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn0,
        inv_mul_cancel₀ (ne_of_gt hn0)]
    have hûineq : ∀ k j, 0 < c k * (∑ l, û k l) + (1 - (n : ℝ) * c k) * û k j := by
      intro k j
      have h := hUineq k j
      have hn0 : 0 < ‖U k‖ := norm_pos_iff.2 (hUne k)
      have hsum : (∑ l, û k l) = (‖U k‖)⁻¹ * (∑ l, U k l) := by
        rw [hû_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      have heq : c k * (∑ l, û k l) + (1 - (n : ℝ) * c k) * û k j
          = (‖U k‖)⁻¹ * (c k * (∑ l, U k l) + (1 - (n : ℝ) * c k) * U k j) := by
        rw [hsum, hû_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      exact mul_pos (inv_pos.2 hn0) h
    -- compactness of the sphere: extract a convergent subsequence
    have hc_tendsto : Tendsto c atTop (𝓝 0) := by
      have hbase : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp := hbase.comp (Filter.tendsto_add_atTop_nat n)
      have hfun : ((fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) ∘ fun a => a + n) = c := by
        funext k
        simp only [Function.comp_apply]
        rw [hc_eq k, Nat.cast_add]
      rw [hfun] at hcomp
      exact hcomp
    have hûsphere : ∀ k, û k ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      intro k
      rw [Metric.mem_sphere, dist_zero_right, hûnorm k]
    obtain ⟨u, hu_sphere, ψ', hψ'mono, hψ'tendsto⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).tendsto_subseq hûsphere
    have hunorm : ‖u‖ = 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at hu_sphere
      exact hu_sphere
    have hu_apply : ∀ j, Tendsto (fun k => û (ψ' k) j) atTop (𝓝 (u j)) := fun j =>
      (tendsto_pi_nhds.mp hψ'tendsto) j
    have hcψ : Tendsto (fun k => c (ψ' k)) atTop (𝓝 0) :=
      hc_tendsto.comp hψ'mono.tendsto_atTop
    have hnonneg : ∀ j, 0 ≤ u j := by
      intro j
      have hsum : Tendsto (fun k => ∑ l, û (ψ' k) l) atTop (𝓝 (∑ l, u l)) :=
        tendsto_finset_sum Finset.univ fun l _ => hu_apply l
      have h1 : Tendsto (fun k => c (ψ' k) * (∑ l, û (ψ' k) l)) atTop
          (𝓝 (0 * (∑ l, u l))) := hcψ.mul hsum
      have h2 : Tendsto (fun k => (1 - (n : ℝ) * c (ψ' k)) * û (ψ' k) j) atTop
          (𝓝 ((1 - (n : ℝ) * 0) * u j)) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul hcψ)).mul (hu_apply j)
      have hmain : Tendsto
          (fun k => c (ψ' k) * (∑ l, û (ψ' k) l) + (1 - (n : ℝ) * c (ψ' k)) * û (ψ' k) j)
          atTop (𝓝 (u j)) := by
        have h := h1.add h2
        simpa using h
      exact ge_of_tendsto' hmain fun k => le_of_lt (hûineq (ψ' k) j)
    -- the limit lies in the range of `Aᵀ`
    have hurange : u ∈ LinearMap.range A.vecMulLinear := by
      have hclosed : IsClosed (LinearMap.range A.vecMulLinear : Set (Fin n → ℝ)) :=
        Submodule.closed_of_finiteDimensional _
      refine hclosed.mem_of_tendsto hψ'tendsto (Eventually.of_forall fun k => ?_)
      show û (ψ' k) ∈ LinearMap.range A.vecMulLinear
      rw [hû_apply]
      exact Submodule.smul_mem _ _ (hUmem (ψ' k))
    obtain ⟨y, hy⟩ := hurange
    refine ⟨y, ?_, ?_⟩
    · intro j
      have h1 : (y ᵥ* A) j = u j := by
        have h2 := congrArg (fun f : Fin n → ℝ => f j) hy
        simpa [Matrix.vecMulLinear_apply] using h2
      rw [h1]
      exact hnonneg j
    · intro hzero
      have hu0 : u = 0 := by
        rw [← hy]
        exact hzero
      rw [hu0] at hunorm
      simp at hunorm
  constructor
  · intro h
    by_contra hcon
    exact h (key hcon)
  · rintro ⟨x, hx0, hxpos⟩ ⟨y, hy, hyne⟩
    have hdot : (y ᵥ* A) ⬝ᵥ x = 0 := by
      rw [← Matrix.dotProduct_mulVec, hx0]
      simp
    have hpos : 0 < (y ᵥ* A) ⬝ᵥ x := by
      rw [dotProduct]
      refine Finset.sum_pos' (fun j _ => ?_) ?_
      · exact mul_nonneg (hy j) (le_of_lt (hxpos j))
      · by_contra hcon
        apply hyne
        ext j
        refine le_antisymm ?_ (hy j)
        by_contra hlt
        exact hcon ⟨j, Finset.mem_univ j, mul_pos (lt_of_not_ge hlt) (hxpos j)⟩
    rw [hdot] at hpos
    linarith
