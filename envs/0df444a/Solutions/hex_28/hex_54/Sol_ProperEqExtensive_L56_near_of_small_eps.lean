-- Prove2me | solution 1 for ProperEqExtensive.L56.near_of_small_eps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:23:25.219483+00:00
-- url     : https://prove2.me/submissions/941aeff9-e0e9-42d6-9906-2dd23aee3d2b

import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2

open Filter Topology

namespace ProperEqExtensive
namespace QNE

theorem qne_mem_acts (T : TFDP) {j : Fin T.k} {σ : Fin T.m} : σ ∈ T.acts j ↔ T.dec σ = some j := by
  simp [TFDP.acts]

theorem qne_anc_root (T : TFDP) (τ : Fin T.m) : T.Anc T.root τ := by
  match h : T.dec τ with
  | none =>
    rw [(T.dec_eq_none_iff τ).1 h]
    exact Relation.ReflTransGen.refl
  | some j => exact Relation.ReflTransGen.tail (qne_anc_root T (T.parent j)) ⟨j, h, rfl⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem qne_le_parent (T : TFDP) {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : x τ ≤ x (T.parent j) := by
  rw [hx.2.1 j]
  exact Finset.single_le_sum (fun i _ => hx.2.2 i) ((qne_mem_acts T).2 h)

theorem qne_le_anc (T : TFDP) {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {b τ : Fin T.m} (h : T.Anc b τ) :
    x τ ≤ x b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact (qne_le_parent T hx hj).trans ih

theorem qne_le_one (T : TFDP) {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) (τ : Fin T.m) : x τ ≤ 1 := by
  have := qne_le_anc T hx (qne_anc_root T τ)
  rwa [hx.1] at this

theorem qne_main (Γ : EFG) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ x : Γ.Profile,
      Γ.IsEpsSeqProperEqFloor ε x → ∃ xs : Γ.Profile, Γ.IsNFProperEqPoint xs ∧ Γ.profDist x xs ≤ δ := by
  by_contra hcon
  push Not at hcon
  have hc : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / ((n : ℝ) + 1) ∧ ∃ x : Γ.Profile,
      Γ.IsEpsSeqProperEqFloor ε x ∧ ∀ xs : Γ.Profile, Γ.IsNFProperEqPoint xs → δ < Γ.profDist x xs := by
    intro n
    obtain ⟨ε, h1, h2, x, h3, h4⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨ε, h1, h2, x, h3, h4⟩
  choose e he0 he1 x hx hfar using hc
  set K : Set Γ.Profile := Set.univ.pi (fun i => Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)) with hK
  have hKc : IsCompact K := isCompact_univ_pi (fun i => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hxK : ∀ n, x n ∈ K := by
    intro n
    simp only [hK, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i σ
    obtain ⟨h1, _, _⟩ := hx n i
    exact ⟨h1.2.2 σ, qne_le_one _ h1 σ⟩
  obtain ⟨xs, _, φ, hφ, hlim⟩ := hKc.tendsto_subseq hxK
  have he : Tendsto (fun n => e (φ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := h1.comp hφ.tendsto_atTop
    refine squeeze_zero (fun n => (he0 (φ n)).le) (fun n => he1 (φ n)) h2
  have hseq : Γ.IsSeqProperEq xs := by
    refine ⟨fun n => x (φ n), fun n => e (φ n), fun n => he0 (φ n), he, hlim, ?_⟩
    intro n i
    obtain ⟨h1, h2, h3⟩ := hx (φ n) i
    exact ⟨h1, fun σ => lt_of_lt_of_le (by have := he0 (φ n); positivity) (h2 σ), h3⟩
  have hnf : Γ.IsNFProperEqPoint xs := (theorem_4_2.2 Γ xs).1 hseq
  have hcont : Continuous (fun y : Γ.Profile => Γ.profDist y xs) := by
    unfold EFG.profDist
    fun_prop
  have hd : Tendsto (fun n => Γ.profDist (x (φ n)) xs) atTop (𝓝 (Γ.profDist xs xs)) :=
    (hcont.tendsto xs).comp hlim
  have hzero : Γ.profDist xs xs = 0 := by simp [EFG.profDist]
  rw [hzero] at hd
  have hev := (tendsto_order.1 hd).2 δ hδ
  obtain ⟨n, hn⟩ := hev.exists
  exact absurd (hfar (φ n) xs hnf) (not_lt.2 hn.le)

end QNE
end ProperEqExtensive

open ProperEqExtensive in
theorem solution (Γ : EFG) (δ : ℝ) (hδ : 0 < δ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ x : Γ.Profile, Γ.IsEpsSeqProperEqFloor ε x → ∃ xs : Γ.Profile, Γ.IsNFProperEqPoint xs ∧ Γ.profDist x xs ≤ δ :=
  ProperEqExtensive.QNE.qne_main Γ δ hδ
