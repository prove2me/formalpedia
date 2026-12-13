-- Prove2me | solution 1 for GlobalTheory.LieDual.eq_top_of_residue
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:47:33.67909+00:00
-- url     : https://prove2.me/submissions/573df41a-118f-42d9-812d-bf8cda788ea3

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {R G : Type} [CommRing R] [AddCommGroup G] [Module R G]
    [Module.Finite R G] [Module.Projective R G] (N : Submodule R (Module.Dual R G))
    (h : ∀ m : Ideal R, m.IsMaximal → ∀ ψ : Module.Dual R G, ∃ χ ∈ N, ∀ x, ψ x - χ x ∈ m) :
    N = ⊤ := by
  have hdual : ∀ m : Ideal R, ∀ φ : Module.Dual R G, (∀ x, φ x ∈ m) →
      φ ∈ m • (⊤ : Submodule R (Module.Dual R G)) := by
    intro m φ hφ
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R G
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
    have key : φ = ∑ i : Fin n, φ (f (Pi.single i 1)) • ((LinearMap.proj i : (Fin n → R) →ₗ[R] R) ∘ₗ s) := by
      ext x
      have h1 : f (s x) = x := by
        have := congrArg (fun g => g x) hs
        simpa using this
      conv_lhs => rw [← h1, pi_eq_sum_univ (s x)]
      simp [map_sum, Finset.sum_apply, mul_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 3
      ext j
      simp [Pi.single_apply, eq_comm]
    rw [key]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem_smul (hφ _) Submodule.mem_top
  rw [eq_top_iff]
  intro ψ _
  let Q := Module.Dual R G ⧸ N
  let q : Q := Submodule.Quotient.mk ψ
  let J : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R Q q)
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hne
    have hle : (⊤ : Submodule R Q) ≤ m • (⊤ : Submodule R Q) := by
      intro y _
      obtain ⟨ψ', rfl⟩ := Submodule.Quotient.mk_surjective N y
      obtain ⟨χ, hχ, hχm⟩ := h m hm ψ'
      have h2 := hdual m (ψ' - χ) hχm
      have h3 : (Submodule.Quotient.mk (ψ' - χ) : Q) ∈
          m • (⊤ : Submodule R Q) := by
        have := Submodule.mem_map_of_mem (f := N.mkQ) h2
        rw [Submodule.map_smul'', ] at this
        simpa using this
      have h4 : (Submodule.Quotient.mk ψ' : Q) = Submodule.Quotient.mk (ψ' - χ) := by
        rw [Submodule.Quotient.eq]; simpa using hχ
      rw [h4]; exact h3
    have hfg : (⊤ : Submodule R Q).FG := Module.Finite.fg_top
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m _ hfg hle
    have hrJ : r ∈ J := by
      have := hr0 q Submodule.mem_top
      simpa [J] using this
    have := hJm hrJ
    exact hm.ne_top (by
      rw [Ideal.eq_top_iff_one]
      have := m.sub_mem (hJm hrJ) hr
      simpa using this)
  have h1 : (1 : R) ∈ J := by rw [hJ]; trivial
  have : q = 0 := by simpa [J] using h1
  exact (Submodule.Quotient.mk_eq_zero N).mp this
