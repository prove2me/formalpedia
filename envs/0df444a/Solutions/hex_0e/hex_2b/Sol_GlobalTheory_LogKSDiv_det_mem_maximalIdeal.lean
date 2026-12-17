-- Prove2me | solution 1 for GlobalTheory.LogKSDiv.det_mem_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:18:59.508546+00:00
-- url     : https://prove2.me/submissions/bcae2c1b-67cd-460a-8ef2-55775e682708

import Mathlib
set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
noncomputable section
open IsLocalRing

theorem solution (k A : Type) [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A] {N : ℕ}
    (g : Fin N → A) (bΩ : Module.Basis (Fin N) A Ω[A⁄k]) (hg : ∀ i, bΩ i = KaehlerDifferential.D k A (g i))
    (δ : Fin N → Derivation k A A) (t : A) (ht : t ∈ maximalIdeal A)
    (hd : KaehlerDifferential.D k A t ∉ (maximalIdeal A) • (⊤ : Submodule A Ω[A⁄k]))
    (hδ : ∀ j, δ j t ∈ Ideal.span {t}) : (Matrix.of fun i j => δ j (g i)).det ∈ maximalIdeal A := by
  classical
  let E := KaehlerDifferential.linearMapEquivDerivation k A (M := A)
  have hE : ∀ (φ : Ω[A⁄k] →ₗ[A] A) (a : A), E φ a = φ (KaehlerDifferential.D k A a) := by
    intro φ a; rfl
  set c : Fin N → A := fun i => bΩ.repr (KaehlerDifferential.D k A t) i with hc
  have hsum : KaehlerDifferential.D k A t = ∑ i, c i • bΩ i := (bΩ.sum_repr _).symm
  have hi0 : ∃ i0, c i0 ∉ maximalIdeal A := by
    by_contra hall
    push Not at hall
    apply hd
    rw [hsum]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem_smul (hall i) trivial)
  obtain ⟨i0, hi0⟩ := hi0
  have hrel : ∀ j, ∑ i, c i * δ j (g i) ∈ maximalIdeal A := by
    intro j
    have h1 : δ j t = ∑ i, c i * δ j (g i) := by
      have := congrArg (E.symm (δ j)) hsum
      rw [map_sum] at this
      simp only [map_smul, smul_eq_mul, hg] at this
      have e : ∀ a, E.symm (δ j) (KaehlerDifferential.D k A a) = δ j a := by
        intro a; rw [← hE, LinearEquiv.apply_symm_apply]
      rw [e] at this
      rw [this]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [e]
    rw [← h1]
    exact (Ideal.span_singleton_le_iff_mem _).2 ht |> fun h => h (hδ j)
  let κ := IsLocalRing.ResidueField A
  have hdet : ((Matrix.of fun i j => δ j (g i)).map (IsLocalRing.residue A)).det = 0 := by
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun i => IsLocalRing.residue A (c i), ?_, ?_⟩
    · intro h
      have := congrFun h i0
      exact hi0 ((IsLocalRing.residue_eq_zero_iff _).1 this)
    · funext j
      have := (IsLocalRing.residue_eq_zero_iff _).2 (hrel j)
      simpa [Matrix.vecMul, dotProduct, map_sum, map_mul] using this
  have : IsLocalRing.residue A (Matrix.of fun i j => δ j (g i)).det = 0 := by
    rw [← hdet]
    exact (RingHom.map_det (IsLocalRing.residue A) _)
  exact (IsLocalRing.residue_eq_zero_iff _).1 this

