-- Prove2me | solution 1 for DiazModulus.finrank_degreeLT_mk_mem_subalgebra_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:33:54.460273+00:00
-- url     : https://prove2.me/submissions/38d6f9cf-95ce-4475-af82-b8e3a0a481d0

import Mathlib
import Theorems.hex_a8.hex_71.Thm_DiazModulus_finrank_adjoinRoot_eq_natDegree

open Polynomial

namespace DiazModulus

theorem finrank_degreeLT_mk_mem_subalgebra_mul_eq_aux_finrank_degreeLT {k : Type*} [Field k] (n : ℕ) :
    Module.finrank k (degreeLT k n) = n := by
  rw [(degreeLTEquiv k n).finrank_eq]; simp

theorem finrank_degreeLT_mk_mem_subalgebra_mul_eq_aux_mk_mod {k : Type*} [Field k] (w : k[X]) (h : k[X]) :
    AdjoinRoot.mk w (h % w) = AdjoinRoot.mk w h := by
  rw [AdjoinRoot.mk_eq_mk]
  exact ⟨-(h / w), by have := EuclideanDomain.mod_add_div h w; linear_combination this⟩

/-- §3.1: `dim N(w, B, f₀) = m + 1 − p` when `deg w ≤ m + 1` (`N = H⁰(C, L)`). -/
theorem finrank_degreeLT_mk_mem_subalgebra_mul_eq {k : Type*} [Field k] (m p : ℕ) (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree ≤ m + 1)
    (hf₀ : IsCoprime f₀ w) (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p)
    (N : Submodule k k[X]) (hN : ∀ f : k[X], f ∈ N ↔ f ∈ degreeLT k (m + 1) ∧
      ∃ b ∈ B, AdjoinRoot.mk w f = b * AdjoinRoot.mk w f₀) :
    Module.finrank k N + p = m + 1 := by
  haveI : FiniteDimensional k (AdjoinRoot w) := (AdjoinRoot.powerBasis hw).finite
  haveI : FiniteDimensional k (degreeLT k (m + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv k (m + 1)).symm
  obtain ⟨a, c, hac⟩ := hf₀
  have hu : AdjoinRoot.mk w a * AdjoinRoot.mk w f₀ = 1 := by
    have := congrArg (AdjoinRoot.mk w) hac
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at this
    exact this
  set V := degreeLT k (m + 1)
  let π : V →ₗ[k] AdjoinRoot w :=
    (LinearMap.mulRight k (AdjoinRoot.mk w a)).comp ((AdjoinRoot.mkₐ w).toLinearMap.comp V.subtype)
  have hπ : ∀ f, π f = AdjoinRoot.mk w (f : k[X]) * AdjoinRoot.mk w a := by intro f; rfl
  have hπsurj : Function.Surjective π := by
    intro x
    obtain ⟨h, hh⟩ := AdjoinRoot.mk_surjective (x * AdjoinRoot.mk w f₀)
    have hmem : h % w ∈ V := by
      rw [mem_degreeLT]
      calc (h % w).degree < w.degree := degree_mod_lt h hw
        _ = w.natDegree := degree_eq_natDegree hw
        _ ≤ ↑(m + 1) := by exact_mod_cast hρ
    refine ⟨⟨h % w, hmem⟩, ?_⟩
    rw [hπ]
    change AdjoinRoot.mk w (h % w) * _ = _
    rw [finrank_degreeLT_mk_mem_subalgebra_mul_eq_aux_mk_mod, hh, mul_assoc, mul_comm (AdjoinRoot.mk w f₀), hu, mul_one]
  let BB := Subalgebra.toSubmodule B
  let ψ := BB.mkQ.comp π
  have hψsurj : Function.Surjective ψ := (Submodule.mkQ_surjective BB).comp hπsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.2 hψsurj, finrank_top, finrank_degreeLT_mk_mem_subalgebra_mul_eq_aux_finrank_degreeLT] at hrk
  have hq := Submodule.finrank_quotient_add_finrank BB
  have hBB : Module.finrank k BB = Module.finrank k B := rfl
  have hNle : N ≤ V := fun f hf => ((hN f).1 hf).1
  have hker : N.comap V.subtype = LinearMap.ker ψ := by
    ext f
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker, ψ,
      LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [hN, hπ]
    constructor
    · rintro ⟨-, b, hb, he⟩
      rw [he, mul_assoc, mul_comm (AdjoinRoot.mk w f₀), hu, mul_one]; exact hb
    · intro h
      refine ⟨f.2, _, h, ?_⟩
      rw [mul_assoc, hu, mul_one]
  have := (Submodule.comapSubtypeEquivOfLe hNle).finrank_eq
  rw [← this, hker]
  omega

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m p : ℕ) (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree ≤ m + 1)
    (hf₀ : IsCoprime f₀ w) (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p)
    (N : Submodule k k[X]) (hN : ∀ f : k[X], f ∈ N ↔ f ∈ degreeLT k (m + 1) ∧
      ∃ b ∈ B, AdjoinRoot.mk w f = b * AdjoinRoot.mk w f₀) :
    Module.finrank k N + p = m + 1 :=
  DiazModulus.finrank_degreeLT_mk_mem_subalgebra_mul_eq m p w f₀ hw hρ hf₀ B hp N hN
