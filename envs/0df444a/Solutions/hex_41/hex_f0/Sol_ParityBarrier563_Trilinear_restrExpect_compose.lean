-- Prove2me | solution 1 for ParityBarrier563.Trilinear.restrExpect_compose
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:58:49.7476+00:00
-- url     : https://prove2.me/submissions/aacabf36-b30a-4506-837c-038422e854f2

import Mathlib
import Definitions.hex_e7.hex_21.Def_ParityBarrier563_Trilinear_Restriction

set_option autoImplicit false

namespace ParityBarrier563.Trilinear.INFAux

open ParityBarrier563.Trilinear

noncomputable def wp (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

lemma weight_eq {V : Type} [Fintype V] (p : ℝ) (ρ : Restriction V) :
    restrictionWeight p ρ = ∏ v, wp p (ρ v) := by
  unfold restrictionWeight
  congr 1

lemma compose_none {V : Type} {φ : Restriction V} {ρ : Restriction (Live φ)} {v : V}
    (h : φ v = none) : compose φ ρ v = ρ ⟨v, h⟩ := by
  unfold compose
  split
  · rfl
  · rename_i c h'; rw [h] at h'; cases h'

lemma compose_some {V : Type} {φ : Restriction V} {ρ : Restriction (Live φ)} {v : V} {c : Bool}
    (h : φ v = some c) : compose φ ρ v = some c := by
  unfold compose
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i c' h'; rw [h] at h'; cases h'; rfl

lemma weight_live {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (φ : Restriction V)
    (ρ : Restriction (Live φ)) :
    restrictionWeight p ρ = ∏ v, (if φ v = none then wp p (compose φ ρ v) else 1) := by
  rw [weight_eq, Finset.prod_ite, Finset.prod_const_one, mul_one]
  rw [Finset.prod_subtype (p := fun v => φ v = none) (Finset.univ.filter (fun v => φ v = none))
    (fun x => by simp) (fun v => wp p (compose φ ρ v))]
  apply Finset.prod_congr rfl
  intro u _
  rw [compose_none u.2]

lemma sum_compose {V : Type} [Fintype V] [DecidableEq V] (φ : Restriction V)
    (F : Restriction V → ℝ) :
    ∑ ρ : Restriction (Live φ), F (compose φ ρ) =
      ∑ σ : Restriction V, if (∀ v c, φ v = some c → σ v = some c) then F σ else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (compose φ) (fun σ u => σ u.1)
  · intro z _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro v c h; exact compose_some h
  · intro x _; exact Finset.mem_univ _
  · intro z _
    funext u
    exact compose_none u.2
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    funext v
    rcases h : φ v with _ | c
    · rw [compose_none h]
    · rw [compose_some h, hx v c h]
  · intro z _; rfl

end ParityBarrier563.Trilinear.INFAux

open ParityBarrier563.Trilinear ParityBarrier563.Trilinear.INFAux in
theorem solution (V : Type) [Fintype V] [DecidableEq V] (p₁ p₂ : ℝ)
    (G : Restriction V → ℝ) :
    restrExpect p₁ (fun φ : Restriction V =>
        restrExpect p₂ (fun ρ : Restriction (Live φ) => G (compose φ ρ))) =
      restrExpect (p₁ * p₂) G := by
  classical
  let h : Option Bool → Option Bool → ℝ := fun sv o =>
    match o with
    | none => p₁ * wp p₂ sv
    | some c => if sv = some c then (1 - p₁) / 2 else 0
  have key : ∀ (σ φ : Restriction V),
      restrictionWeight p₁ φ *
        (if (∀ v c, φ v = some c → σ v = some c) then
          (∏ v, (if φ v = none then wp p₂ (σ v) else 1)) * G σ else 0) =
      G σ * ∏ v, h (σ v) (φ v) := by
    intro σ φ
    rw [weight_eq]
    split_ifs with hc
    · rw [← mul_assoc, ← Finset.prod_mul_distrib, mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro v _
      rcases hv : φ v with _ | c
      · simp [h]; left; rfl
      · simp [h, wp, hc v c hv]
    · push Not at hc
      obtain ⟨v, c, hv, hne⟩ := hc
      rw [mul_zero, Finset.prod_eq_zero (Finset.mem_univ v)]
      · ring
      · simp [h, hv, hne]
  have hsum : ∀ σ : Restriction V, ∑ φ : Restriction V, ∏ v, h (σ v) (φ v) =
      restrictionWeight (p₁ * p₂) σ := by
    intro σ
    rw [weight_eq, ← Fintype.prod_sum (fun v o => h (σ v) o)]
    congr 1; funext v
    rw [Fintype.sum_option, Fintype.sum_bool]
    rcases σ v with _ | c
    · simp [h, wp]
    · cases c <;> simp [h, wp] <;> ring
  unfold restrExpect
  have inner : ∀ φ : Restriction V,
      ∑ ρ : Restriction (Live φ), restrictionWeight p₂ ρ * G (compose φ ρ) =
      ∑ σ : Restriction V, if (∀ v c, φ v = some c → σ v = some c) then
          (∏ v, (if φ v = none then wp p₂ (σ v) else 1)) * G σ else 0 := by
    intro φ
    simp_rw [weight_live]
    rw [sum_compose φ (fun σ => (∏ v, (if φ v = none then wp p₂ (σ v) else 1)) * G σ)]
  simp_rw [inner, Finset.mul_sum, key]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hsum, mul_comm]
