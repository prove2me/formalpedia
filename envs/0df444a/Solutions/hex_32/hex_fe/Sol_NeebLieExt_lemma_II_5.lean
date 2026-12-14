-- Prove2me | solution 1 for NeebLieExt.lemma_II_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:42:23.463701+00:00
-- url     : https://prove2.me/submissions/c0aa0bc9-b31b-4aff-b018-adeb787569de

import Mathlib
import Definitions.hex_76.hex_73.Def_NeebLieExt_IsTopLieAlgebra
import Definitions.hex_eb.hex_ca.Def_NeebLieExt_IsCochain2
import Definitions.hex_ea.hex_54.Def_NeebLieExt_twistedBracket
import Definitions.hex_7d.hex_9c.Def_NeebLieExt_gaugeS

universe u v

open NeebLieExt

theorem solution {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [CharZero K] {n : Type u} [LieRing n] [LieAlgebra K n] [TopologicalSpace n] [IsTopologicalAddGroup n] [ContinuousSMul K n] [T2Space n] [IsTopLieAlgebra n] {g : Type v} [LieRing g] [LieAlgebra K g] [TopologicalSpace g] [IsTopologicalAddGroup g] [ContinuousSMul K g] [T2Space g] [IsTopLieAlgebra g] (S S' : g →ₗ[K] LieDerivation K n n) (ω ω' : g → g → n) (hω : IsCochain2 K ω) (hω' : IsCochain2 K ω') (α : n ≃ₗ⁅K⁆ n) (β : g ≃ₗ⁅K⁆ g) (γ : g →L[K] n) :
    let φ : n × g → n × g := fun p => (α p.1 + γ (β p.2), β p.2)
    (Function.Bijective φ ∧
        ∀ p p' : n × g, φ (twistedBracket S ω p p') = twistedBracket S' ω' (φ p) (φ p')) ↔
      ((∀ (x : g) (m : n), α (S (β.symm x) (α.symm m)) = S' x m + ⁅γ x, m⁆) ∧
        (∀ x y : g, α (ω (β.symm x) (β.symm y)) = gaugeω S' ω' γ x y)) := by
  intro φ
  constructor
  · rintro ⟨-, hbr⟩
    have h2 : ∀ x y : g, α (ω (β.symm x) (β.symm y)) = gaugeω S' ω' γ x y := by
      intro x y
      have := congrArg Prod.fst (hbr (0, β.symm x) (0, β.symm y))
      simp only [φ, twistedBracket, gaugeω, dS1] at this ⊢
      simp only [LieEquiv.map_lie, LieEquiv.apply_symm_apply] at this
      simp at this
      rw [eq_sub_of_add_eq this]
      abel
    refine ⟨?_, h2⟩
    intro x m
    have := congrArg Prod.fst (hbr (0, β.symm x) (α.symm m, 0))
    simp only [φ, twistedBracket] at this
    simp at this
    have h20 := h2 x 0
    simp [gaugeω, dS1] at h20
    rw [h20] at this
    rw [add_right_cancel this, add_comm]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a, x⟩ ⟨b, y⟩ h
      simp only [φ, Prod.mk.injEq] at h
      obtain ⟨h1', h2'⟩ := h
      have hxy : x = y := β.injective h2'
      subst hxy
      have hab : a = b := α.injective (add_right_cancel h1')
      subst hab
      rfl
    · rintro ⟨b, y⟩
      refine ⟨(α.symm (b - γ y), β.symm y), ?_⟩
      simp [φ]
    · rintro ⟨a, x⟩ ⟨a', x'⟩
      have e1 := h1 (β x) (α a')
      have e2 := h1 (β x') (α a)
      have e3 := h2 (β x) (β x')
      simp only [LieEquiv.symm_apply_apply] at e1 e2 e3
      simp only [φ, twistedBracket, gaugeω, dS1] at e3 ⊢
      ext
      · simp only [map_add, map_sub, LieEquiv.map_lie, e1, e2, e3, lie_add, add_lie]
        rw [← lie_skew (γ (β x')) (α a)]
        abel
      · simp only [LieEquiv.map_lie]
