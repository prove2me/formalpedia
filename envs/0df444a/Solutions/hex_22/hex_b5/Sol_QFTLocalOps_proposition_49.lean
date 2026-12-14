-- Prove2me | solution 1 for QFTLocalOps.proposition_49
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:43:54.864247+00:00
-- url     : https://prove2.me/submissions/2f6e5ed0-8d64-4ea8-9991-c055d4b39f26

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_f2.hex_d7.Def_QFTLocalOps_AQFT

open scoped Manifold Topology ContDiff
open Set Filter

open QFTLocalOps

namespace P2M_22b5f42b

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {st : Spacetime E M} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

/-- monotonicity of the net on arbitrary sets -/
lemma alg_mono (N : AQFTNet st H) {S T : Set M} (h : S ⊆ T) :
    (N.alg S : Set (H →L[ℂ] H)) ⊆ N.alg T := by
  rw [N.generated S, N.generated T]
  apply Set.centralizer_subset
  apply Set.centralizer_subset
  intro x hx
  simp only [Set.mem_iUnion] at hx ⊢
  obtain ⟨R, ⟨hR1, hR2⟩, hx⟩ := hx
  exact ⟨R, ⟨hR1, hR2.trans h⟩, hx⟩

lemma perp_mono (st : Spacetime E M) {S T : Set M} (h : S ⊆ T) : st.perp T ⊆ st.perp S := by
  intro x hx hxS
  apply hx
  rcases hxS with hxS | hxS
  · left
    obtain ⟨p, hp, hpx⟩ := hxS
    exact ⟨p, h hp, hpx⟩
  · right
    obtain ⟨p, hp, hpx⟩ := hxS
    exact ⟨p, h hp, hpx⟩

/-- elements of `A(S)` and `A(T)` commute if all generating regions are causally disjoint -/
lemma alg_commute (N : AQFTNet st H) {S T : Set M}
    (hd : ∀ R R' : Set M, st.IsBoundedRegion R → R ⊆ S → st.IsBoundedRegion R' → R' ⊆ T →
      st.Disj R R') :
    ∀ a ∈ (N.alg S : Set (H →L[ℂ] H)), ∀ b ∈ (N.alg T : Set (H →L[ℂ] H)), a * b = b * a := by
  intro a ha b hb
  rw [N.generated S] at ha
  rw [N.generated T] at hb
  set US := ⋃ (R : Set M) (_ : st.IsBoundedRegion R ∧ R ⊆ S), (N.alg R : Set (H →L[ℂ] H))
  set UT := ⋃ (R : Set M) (_ : st.IsBoundedRegion R ∧ R ⊆ T), (N.alg R : Set (H →L[ℂ] H))
  have h1 : US ⊆ Set.centralizer UT := by
    intro x hx y hy
    simp only [US, UT, Set.mem_iUnion] at hx hy
    obtain ⟨R, ⟨hR1, hR2⟩, hx⟩ := hx
    obtain ⟨R', ⟨hR1', hR2'⟩, hy⟩ := hy
    exact (N.microcausal R R' hR1 hR1' (hd R R' hR1 hR2 hR1' hR2') x hx y hy).symm
  have h2 : Set.centralizer (Set.centralizer UT) ⊆ Set.centralizer US :=
    Set.centralizer_subset h1
  have hb' : b ∈ Set.centralizer US := h2 hb
  exact (ha b hb').symm

lemma disj_of_perp (st : Spacetime E M) {O R R' : Set M} (hR : R ⊆ O) (hR' : R' ⊆ st.perp O) :
    st.Disj R R' := by
  intro r hr hrJ
  rcases hrJ with h | h
  · obtain ⟨p, hp, hpr⟩ := h
    apply hR' hp
    right
    exact ⟨r, hR hr, hpr⟩
  · obtain ⟨p, hp, hpr⟩ := h
    apply hR' hp
    left
    exact ⟨r, hR hr, hpr⟩

lemma alg_perp_commute (N : AQFTNet st H) (O : Set M) :
    ∀ a ∈ (N.alg O : Set (H →L[ℂ] H)), ∀ b ∈ (N.alg (st.perp O) : Set (H →L[ℂ] H)),
      a * b = b * a :=
  alg_commute N (fun _ _ _ hR _ hR' => disj_of_perp st hR hR')


lemma local_of_commute (N : AQFTNet st H) {A : ℕ}
    (Ω : Fin A → (H →L[ℂ] H) → (H →L[ℂ] H)) (hΩ : IsNormalInstrument Ω)
    (K : Fin A → ℕ → H →L[ℂ] H) (hK : IsKrausDecomposition Ω K) (O : Set M)
    (hc : ∀ a j, K a j ∈ Set.centralizer (N.alg (st.perp O) : Set (H →L[ℂ] H))) :
    N.IsLocalTo O (fun x => ∑ a, Ω a x) := by
  intro x hx
  ext v
  have key : ∀ a, Ω a x v = x (Ω a 1 v) := by
    intro a
    have h1 := hK a x v
    have h2 := x.hasSum (hK a 1 v)
    have heq : (fun j => (K a j * x * star (K a j)) v) =
        (fun j => x ((K a j * 1 * star (K a j)) v)) := by
      funext j
      have hxK : x * K a j = K a j * x := hc a j x hx
      rw [mul_one, ← hxK]
      rfl
    rw [heq] at h1
    exact h1.unique h2
  show (∑ a, Ω a x) v = x v
  rw [ContinuousLinearMap.sum_apply]
  simp_rw [key]
  rw [← map_sum, ← ContinuousLinearMap.sum_apply, hΩ.2]
  rfl

lemma commute_of_local (N : AQFTNet st H) {A : ℕ}
    (Ω : Fin A → (H →L[ℂ] H) → (H →L[ℂ] H)) (hΩ : IsNormalInstrument Ω)
    (K : Fin A → ℕ → H →L[ℂ] H) (hK : IsKrausDecomposition Ω K) (O : Set M)
    (hloc : N.IsLocalTo O (fun x => ∑ a, Ω a x)) :
    ∀ a j, K a j ∈ Set.centralizer (N.alg (st.perp O) : Set (H →L[ℂ] H)) := by
  intro a₀ j₀ x hx
  have hxs : star x ∈ N.alg (st.perp O) := star_mem hx
  have hxxs : x * star x ∈ N.alg (st.perp O) := mul_mem hx hxs
  have hl1 : (∑ a, Ω a x) = x := hloc x hx
  have hl2 : (∑ a, Ω a (star x)) = star x := hloc _ hxs
  have hl3 : (∑ a, Ω a (x * star x)) = x * star x := hloc _ hxxs
  have hl4 : (∑ a, Ω a 1) = 1 := hΩ.2
  let C : Fin A → ℕ → H →L[ℂ] H := fun a j => K a j * x - x * K a j
  have hzero : ∀ v : H, ∀ a j, star (C a j) v = 0 := by
    intro v
    let S : Fin A → H := fun a => Ω a (x * star x) v - Ω a x (star x v)
      - x (Ω a (star x) v) + x (Ω a 1 (star x v))
    have hS : ∀ a, HasSum (fun j => ‖star (C a j) v‖ ^ 2) (RCLike.re (inner ℂ v (S a))) := by
      intro a
      have h1 := hK a (x * star x) v
      have h2 := hK a x (star x v)
      have h3 := x.hasSum (hK a (star x) v)
      have h4 := x.hasSum (hK a 1 (star x v))
      have h := ((h1.sub h2).sub h3).add h4
      have h' := (innerSL ℂ v).hasSum h
      have h'' := Complex.reCLM.hasSum h'
      convert h'' using 1
      swap
      · rfl
      funext j
      have e1 : C a j * star (C a j) = K a j * (x * star x) * star (K a j)
          - K a j * x * star (K a j) * star x - x * (K a j * star x * star (K a j))
          + x * (K a j * 1 * star (K a j)) * star x := by
        simp only [C, star_sub, star_mul, mul_one]
        noncomm_ring
      have e2 : inner ℂ v ((C a j * star (C a j)) v) = ((‖star (C a j) v‖ ^ 2 : ℝ) : ℂ) := by
        rw [ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      have e3 : (C a j * star (C a j)) v = (K a j * (x * star x) * star (K a j)) v
          - (K a j * x * star (K a j)) (star x v) - x ((K a j * star x * star (K a j)) v)
          + x ((K a j * 1 * star (K a j)) (star x v)) := by
        rw [e1]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.mul_apply]
      simp only [innerSL_apply_apply, Complex.reCLM_apply]
      rw [← e3, e2, Complex.ofReal_re]
    have hsum : ∑ a, RCLike.re (inner ℂ v (S a)) = 0 := by
      rw [← map_sum, ← inner_sum]
      have : ∑ a, S a = 0 := by
        simp only [S, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [← ContinuousLinearMap.sum_apply, ← ContinuousLinearMap.sum_apply, ← map_sum,
          ← ContinuousLinearMap.sum_apply, ← map_sum, ← ContinuousLinearMap.sum_apply,
          hl1, hl2, hl3, hl4]
        simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
        abel
      rw [this, inner_zero_right, map_zero]
    have hnn : ∀ a, 0 ≤ RCLike.re (inner ℂ v (S a)) :=
      fun a => (hS a).nonneg (fun j => by positivity)
    have hz : ∀ a, RCLike.re (inner ℂ v (S a)) = 0 := by
      intro a
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hnn a)).1 hsum a (Finset.mem_univ a)
    intro a j
    have ha := hS a
    rw [hz a, hasSum_zero_iff_of_nonneg (fun j => by positivity)] at ha
    have hj := congrFun ha j
    simp only [Pi.zero_apply] at hj
    have : ‖star (C a j) v‖ = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hj
      exact this
    exact norm_eq_zero.1 this
  have hC0 : star (C a₀ j₀) = 0 := by
    ext v
    rw [hzero v a₀ j₀]
    rfl
  have hC : C a₀ j₀ = 0 := star_eq_zero.1 hC0
  have : K a₀ j₀ * x - x * K a₀ j₀ = 0 := hC
  exact (sub_eq_zero.1 this).symm

end P2M_22b5f42b

open P2M_22b5f42b in
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {st : Spacetime E M} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N : AQFTNet st H) {A : ℕ}
    (Ω : Fin A → (H →L[ℂ] H) → (H →L[ℂ] H)) (hΩ : IsNormalInstrument Ω)
    (K : Fin A → ℕ → H →L[ℂ] H) (hK : IsKrausDecomposition Ω K)
    (hKA : ∀ a j, K a j ∈ N.alg univ) (O : Set M) (hO : IsCompact O) :
    (N.IsLocalTo O (fun x => ∑ a, Ω a x) ↔
      ∀ a j, K a j ∈ Set.centralizer (N.alg (st.perp O) : Set (H →L[ℂ] H))) ∧
    ((∀ a j, K a j ∈ N.alg O) → N.IsLocalTo O (fun x => ∑ a, Ω a x)) ∧
    (N.IsLocalTo O (fun x => ∑ a, Ω a x) → N.HasHaag →
      ∀ R : Set M, st.IsRegion R → IsConnected R → O ⊆ R → ∀ a j, K a j ∈ N.alg R) := by
  have part1 : N.IsLocalTo O (fun x => ∑ a, Ω a x) ↔
      ∀ a j, K a j ∈ Set.centralizer (N.alg (st.perp O) : Set (H →L[ℂ] H)) :=
    ⟨commute_of_local N Ω hΩ K hK O, local_of_commute N Ω hΩ K hK O⟩
  refine ⟨part1, ?_, ?_⟩
  · intro hO'
    apply local_of_commute N Ω hΩ K hK O
    intro a j m hm
    exact (alg_perp_commute N O (K a j) (hO' a j) m hm).symm
  · intro hloc hHaag R hR _ hOR a j
    have hc := commute_of_local N Ω hΩ K hK O hloc a j
    apply hHaag (K a j) (hKA a j) R hR _ R hR subset_rfl
    intro b hb
    have hb' : b ∈ (N.alg (st.perp O) : Set (H →L[ℂ] H)) :=
      alg_mono N (perp_mono st hOR) hb
    exact (hc b hb').symm
