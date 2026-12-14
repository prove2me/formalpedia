-- Prove2me | solution 1 for SymBreakQGT.lemma_J_12
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:03:52.904489+00:00
-- url     : https://prove2.me/submissions/3e5cb681-1328-4ea5-b802-0f5d58c1df90

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped InnerProductSpace

noncomputable section
namespace Spin
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {P M H : W →ₗ[ℂ] W}

def chain (P : W →ₗ[ℂ] W) (v : W) : ℕ → W
  | 0 => v
  | n+1 => P (chain P v n)

/-- Start at a lowest eigenvalue. The lowering operator annihilates this vector. -/
theorem bottom [Nontrivial W] (hs : H.IsSymmetric)
    (hm : H * M - M * H = -M) :
    ∃ (a b : ℝ) (v : W), v ≠ 0 ∧ H v = (a : ℂ) • v ∧ M v = 0 ∧
      ∀ (x : W) (t : ℝ), H x = (t : ℂ) • x → b < t → x = 0 := by
  let n := Module.finrank ℂ W
  let f := hs.eigenvalues (n := n) rfl
  have hn : 0 < n := Module.finrank_pos
  have hn' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image _ f hn'
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image _ f hn'
  have inRange (x : W) (t : ℝ) (hx : H x = (t : ℂ) • x) (hx0 : x ≠ 0) :
      f i ≤ t ∧ t ≤ f j := by
    have he : Module.End.HasEigenvalue H (t : ℂ) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩
    obtain ⟨l, hl⟩ := hs.exists_eigenvalues_eq (n := n) rfl he
    rw [← show f l = t from Complex.ofReal_injective hl]
    exact ⟨hi _ (Finset.mem_univ _), hj _ (Finset.mem_univ _)⟩
  let v := hs.eigenvectorBasis (n := n) rfl i
  have hv : H v = (f i : ℂ) • v := hs.apply_eigenvectorBasis rfl i
  refine ⟨f i, f j, v, (hs.hasEigenvector_eigenvectorBasis rfl i).2, hv, ?_, ?_⟩
  · by_contra h
    have he : H (M v) = ((f i - 1 : ℝ) : ℂ) • M v := by
      have he' := DFunLike.congr_fun hm v
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hv,
        map_smul, LinearMap.neg_apply, sub_eq_iff_eq_add] at he'
      rw [he', Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      abel
    linarith [(inRange _ _ he h).1]
  · intro x t hx ht
    by_contra h
    exact ht.not_ge (inRange x t hx h).2

omit [FiniteDimensional ℂ W] in
theorem weights {a : ℝ} {v : W} (hp : H * P - P * H = P)
    (hv : H v = (a : ℂ) • v) (n : ℕ) :
    H (chain P v n) = ((a + n : ℝ) : ℂ) • chain P v n := by
  induction n with
  | zero => simpa [chain] using hv
  | succ n ih =>
    have he := DFunLike.congr_fun hp (chain P v n)
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, ih,
      map_smul, sub_eq_iff_eq_add] at he
    rw [chain, he, Nat.cast_succ, ← add_assoc, Complex.ofReal_add (a + n : ℝ) 1,
      Complex.ofReal_one, add_smul, one_smul, add_comm]

omit [FiniteDimensional ℂ W] in
theorem descend {a : ℝ} {v : W} (hp : H * P - P * H = P)
    (hpm : P * M - M * P = (2 : ℂ) • H) (hv : H v = (a : ℂ) • v)
    (hm : M v = 0) (n : ℕ) :
    M (chain P v (n+1)) = ((-(n + 1) * (2 * a + n) : ℝ) : ℂ) • chain P v n := by
  induction n with
  | zero =>
    have he := DFunLike.congr_fun hpm v
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hm, map_zero,
      LinearMap.smul_apply, hv, zero_sub, neg_eq_iff_eq_neg] at he
    simp only [chain, he]
    push_cast
    module
  | succ n ih =>
    have he := DFunLike.congr_fun hpm (chain P v (n+1))
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
      weights hp hv, ih, map_smul, sub_eq_iff_eq_add'] at he
    rw [chain, eq_sub_iff_add_eq.mpr he.symm]
    rw [chain]
    push_cast
    module

/-- At the top of the ladder the last lowering coefficient must vanish. -/
theorem ladder [Nontrivial W] (hs : H.IsSymmetric) (hp : H * P - P * H = P)
    (hm : H * M - M * H = -M) (hpm : P * M - M * P = (2 : ℂ) • H) :
    ∃ (k : ℕ) (z : ℕ → W), (∀ n ≤ k, z n ≠ 0) ∧ z (k+1) = 0 ∧ M (z 0) = 0 ∧
      (∀ n, H (z n) = ((-(k : ℝ)/2 + n : ℝ) : ℂ) • z n) ∧
      (∀ n, P (z n) = z (n+1)) ∧
      (∀ n, M (z (n+1)) = ((((k : ℝ)-n) * (n+1) : ℝ) : ℂ) • z n) := by
  classical
  obtain ⟨a, b, v, hv, he, hz, hb⟩ := bottom hs hm
  obtain ⟨N, hn⟩ := exists_nat_gt (b-a)
  have hend : ∃ n : ℕ, chain P v (n+1) = 0 := by
    exact ⟨N, hb _ _ (weights hp he _) (by push_cast; linarith)⟩
  let k := Nat.find hend
  have hk : chain P v (k+1) = 0 := Nat.find_spec hend
  have hne (n : ℕ) (h : n ≤ k) : chain P v n ≠ 0 := by
    cases n with
    | zero => exact hv
    | succ j => exact Nat.find_min hend (show j < k from h)
  have ha : a = -(k : ℝ)/2 := by
    have hd := descend hp hpm he hz k
    rw [hk, map_zero, eq_comm, smul_eq_zero, or_iff_left (hne k le_rfl),
      Complex.ofReal_eq_zero, mul_eq_zero] at hd
    rcases hd with hd|hd
    · linarith [Nat.cast_nonneg (α := ℝ) k]
    · linarith
  subst a
  refine ⟨k, chain P v, hne, hk, hz, weights hp he, fun _ => rfl, fun n => ?_⟩
  rw [descend hp hpm he hz]
  ring_nf

def normalize (x : W) : W := ((‖x‖ : ℂ)⁻¹) • x

omit [FiniteDimensional ℂ W] in
lemma unit {x : W} (h : x ≠ 0) : ‖normalize x‖ = 1 := by
  rw [normalize, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

omit [FiniteDimensional ℂ W] in
lemma eig_normalize {x : W} {a : ℂ} (h : H x = a • x) : H (normalize x) = a • normalize x := by
  rw [normalize, map_smul, h, smul_comm]

/-- If the squared raising coefficient is c, both adjacent matrix
elements in the normalized chain are its nonnegative square root. -/
theorem step (hadj : LinearMap.adjoint P = M) {x y : W} {c : ℝ}
    (hc : 0 < c) (h : P x = y) (g : M y = (c : ℂ) • x) :
    P (normalize x) = (Real.sqrt c : ℂ) • normalize y ∧
    M (normalize y) = (Real.sqrt c : ℂ) • normalize x := by
  have hn : ‖y‖ ^ 2 = c * ‖x‖ ^ 2 := by
    have e := LinearMap.adjoint_inner_left P x y
    rw [hadj, g, h, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at e
    apply Complex.ofReal_injective
    push_cast
    exact e.symm
  have hnorm : ‖y‖ = Real.sqrt c * ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hc.le, hn]
  have hroot : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  constructor
  · rw [normalize, normalize, map_smul, h, hnorm, Complex.ofReal_mul, smul_smul,
      mul_inv, mul_inv_cancel_left₀ hroot]
  · rw [normalize, normalize, map_smul, g, hnorm, Complex.ofReal_mul, smul_smul,
      smul_smul, mul_inv]
    have he : (c : ℂ) = (Real.sqrt c : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hc.le]
    congr 1
    calc
      _ = (Real.sqrt c : ℂ)⁻¹ * (‖x‖ : ℂ)⁻¹ * (Real.sqrt c : ℂ)^2 := by rw [← he]
      _ = _ := by rw [mul_right_comm, sq, inv_mul_cancel_left₀ hroot]

omit [FiniteDimensional ℂ W] in
lemma orthogonal_weights (hs : H.IsSymmetric) {a b : ℝ} (h : a ≠ b) {x y : W}
    (hx : H x = (a : ℂ) • x) (hy : H y = (b : ℂ) • y) : ⟪x,y⟫_ℂ = 0 := by
  have he := hs x y
  rw [hx, hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left (fun h' => h (Complex.ofReal_injective h'))

omit [FiniteDimensional ℂ W] in
lemma stableSpan {ι : Type} {v : ι → W}
    (h : ∀ i, H (v i) ∈ Submodule.span ℂ (Set.range v)) :
    ∀ x ∈ Submodule.span ℂ (Set.range v), H x ∈ Submodule.span ℂ (Set.range v) := by
  change Submodule.span ℂ (Set.range v) ≤ (Submodule.span ℂ (Set.range v)).comap H
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact h i

theorem normBound {k : ℕ} (b : OrthonormalBasis (Fin (k+1)) ℂ W)
    (hadj : LinearMap.adjoint P = M)
    (h : ∀ i, M (P (b i)) = ((((k : ℝ)-i.val)*(i.val+1) : ℝ) : ℂ) • b i) :
    ‖LinearMap.toContinuousLinearMap P‖ ≤ (k : ℝ)/2 + 1/2 := by
  let r := (k : ℝ)/2 + 1/2
  have hr : 0 ≤ r := by unfold r; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  change ‖P x‖ ≤ r * ‖x‖
  apply le_of_sq_le_sq _ (mul_nonneg hr (norm_nonneg _))
  have he : ⟪M (P x), x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
    rw [← hadj, LinearMap.adjoint_inner_left]
  have he' : (⟪M (P x), x⟫_ℂ).re = ‖P x‖ ^ 2 := by
    rw [he]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (P x)
  rw [← he', ← b.sum_inner_mul_inner, Complex.re_sum, mul_pow, ← b.sum_sq_norm_inner_left,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have ha : ⟪M (P x), b i⟫_ℂ = ⟪x, M (P (b i))⟫_ℂ := by
    rw [← hadj, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  rw [ha, h, inner_smul_right, mul_assoc, ← inner_conj_symm (b i) x, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold r
  nlinarith [sq_nonneg ((k : ℝ) - 2 * i.val - 1)]

end Spin
open Spin
theorem solution {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W] (Jp Jm J3 : W →ₗ[ℂ] W)
    (h3p : J3 * Jp - Jp * J3 = Jp) (h3m : J3 * Jm - Jm * J3 = -Jm)
    (hpm : Jp * Jm - Jm * Jp = (2 : ℂ) • J3)
    (hadj : LinearMap.adjoint Jp = Jm) (h3adj : LinearMap.adjoint J3 = J3)
    (hirr : ∀ S : Submodule ℂ W, (∀ v ∈ S, Jp v ∈ S) → (∀ v ∈ S, Jm v ∈ S) →
      (∀ v ∈ S, J3 v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ (k : ℕ) (b : OrthonormalBasis (Fin (k + 1)) ℂ W),
      let j : ℝ := k / 2
      let mval : Fin (k + 1) → ℝ := fun i => -j + i
      (∀ i, J3 (b i) = (mval i : ℂ) • b i) ∧
      (∀ i : Fin (k + 1), Jp (b i) =
        if h : (i : ℕ) + 1 < k + 1 then
          (Real.sqrt ((j - mval i) * (j + mval i + 1)) : ℂ) • b ⟨i + 1, h⟩ else 0) ∧
      (∀ i : Fin (k + 1), Jm (b i) =
        if h : 1 ≤ (i : ℕ) then
          (Real.sqrt ((j + mval i) * (j - mval i + 1)) : ℂ) • b ⟨i - 1, by omega⟩ else 0) ∧
      Module.finrank ℂ W = k + 1 ∧
      ‖LinearMap.toContinuousLinearMap Jp‖ = ‖LinearMap.toContinuousLinearMap Jm‖ ∧
      ‖LinearMap.toContinuousLinearMap Jp‖ ≤ j + 1 / 2 := by
  have hs : J3.IsSymmetric := by
    intro x y
    simpa only [h3adj] using LinearMap.adjoint_inner_left J3 y x
  obtain ⟨k, z, hnz, htop, hbottom, hw, hp, hm⟩ := ladder hs h3p h3m hpm
  let j : ℝ := k / 2
  let μ : Fin (k + 1) → ℝ := fun i => -j + i
  let u : Fin (k + 1) → W := fun i => Spin.normalize (z i.val)
  have hw' (i : Fin (k+1)) : J3 (u i) = (μ i : ℂ) • u i := by
    simpa only [u, μ, j, neg_div] using eig_normalize (hw i.val)
  have hu : Orthonormal ℂ u := by
    refine ⟨fun i => Spin.unit (hnz _ (Nat.le_of_lt_succ i.isLt)), ?_⟩
    intro i l hil
    have he : μ i ≠ μ l := by
      intro he
      have hc : (i.val : ℝ) = (l.val : ℝ) := add_left_cancel he
      exact hil (Fin.ext (Nat.cast_injective (R := ℝ) hc))
    exact orthogonal_weights hs he (hw' i) (hw' l)
  have factors (n : ℕ) (h : n < k) :=
    step hadj (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr h : (n : ℝ) < k)) (by positivity))
      (hp n) (hm n)
  have raise (i : Fin (k+1)) : Jp (u i) =
      if h : (i : ℕ) + 1 < k + 1 then
        (Real.sqrt ((j - μ i) * (j + μ i + 1)) : ℂ) • u ⟨i + 1, h⟩ else 0 := by
    split
    next h =>
      rw [show (j - μ i) * (j + μ i + 1) = ((k : ℝ)-i.val) * (i.val+1) by
        unfold μ j; ring]
      exact (factors i.val (by omega)).1
    next h =>
      have he : i.val = k := by omega
      unfold u Spin.normalize
      rw [map_smul, hp, he, htop, smul_zero]
  have lower (i : Fin (k+1)) : Jm (u i) =
      if h : 1 ≤ (i : ℕ) then
        (Real.sqrt ((j + μ i) * (j - μ i + 1)) : ℂ) • u ⟨i - 1, by omega⟩ else 0 := by
    split
    next h =>
      have he := (factors (i.val-1) (by omega)).2
      rw [Nat.sub_add_cancel h] at he
      rw [show (j + μ i) * (j - μ i + 1) =
        ((k : ℝ) - ((i.val - 1 : ℕ) : ℝ)) * (((i.val - 1 : ℕ) : ℝ) + 1) by
          unfold μ j; rw [Nat.cast_sub h, Nat.cast_one]; ring]
      exact he
    next h =>
      have he : i.val = 0 := by omega
      unfold u Spin.normalize
      rw [map_smul, he, hbottom, smul_zero]
  let S := Submodule.span ℂ (Set.range u)
  have inside (i : Fin (k+1)) : u i ∈ S := Submodule.subset_span (Set.mem_range_self _)
  have hip (i : Fin (k+1)) : Jp (u i) ∈ S := by
    rw [raise]
    split
    · exact S.smul_mem _ (inside _)
    · exact S.zero_mem
  have him (i : Fin (k+1)) : Jm (u i) ∈ S := by
    rw [lower]
    split
    · exact S.smul_mem _ (inside _)
    · exact S.zero_mem
  have hi3 (i : Fin (k+1)) : J3 (u i) ∈ S := by
    rw [hw']
    exact S.smul_mem _ (inside i)
  have ht : S = ⊤ :=
    (hirr S (stableSpan hip) (stableSpan him) (stableSpan hi3)).resolve_left fun hb =>
      hu.ne_zero 0 (S.eq_bot_iff.mp hb _ (inside 0))
  let b : OrthonormalBasis (Fin (k+1)) ℂ W := OrthonormalBasis.mk hu ht.ge
  have hb : ⇑b = u := OrthonormalBasis.coe_mk _ _
  refine ⟨k, b, ?_⟩
  dsimp only
  rw [hb]
  refine ⟨hw', raise, lower, ?_, ?_, ?_⟩
  · simpa using Module.finrank_eq_card_basis b.toBasis
  · let _ := FiniteDimensional.complete ℂ W
    rw [← hadj, LinearMap.adjoint_toContinuousLinearMap, ContinuousLinearMap.adjoint.norm_map]
  · apply normBound b hadj
    intro i
    rw [hb]
    unfold u Spin.normalize
    rw [map_smul, hp, map_smul, hm, smul_comm]
