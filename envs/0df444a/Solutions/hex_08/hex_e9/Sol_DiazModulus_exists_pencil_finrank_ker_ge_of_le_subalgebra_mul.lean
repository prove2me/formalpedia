-- Prove2me | solution 1 for DiazModulus.exists_pencil_finrank_ker_ge_of_le_subalgebra_mul
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:32:12.280452+00:00
-- url     : https://prove2.me/submissions/8d7b869a-0545-498c-8b04-0ebfc44de19c

import Mathlib
import Theorems.hex_09.hex_2b.Thm_DiazModulus_finrank_degreeLT_mk_mem_subalgebra_mul_eq
import Theorems.hex_fd.hex_2e.Thm_DiazModulus_exists_pencil_finrank_ker_subalgebra_mul_ge

open Polynomial

namespace DiazModulus

/-- Lemma H (linear form): from `U ⊆ {z : az, bz ∈ N}` to
`dim {z : az, bz ∈ F} ≥ dim U − 2(dim N − dim F)`. -/
theorem exists_pencil_finrank_ker_ge_of_le_subalgebra_mul_aux_lemH {k : Type*} [Field k] (F N U : Submodule k k[X]) [FiniteDimensional k N] (hFN : F ≤ N)
    (a b : k[X]) (ha : a ≠ 0) (hb : b ≠ 0) (hU : ∀ z ∈ U, a * z ∈ N ∧ b * z ∈ N) :
    Module.finrank k U + 2 * Module.finrank k F ≤
      Module.finrank k ↥(F.comap (LinearMap.mulLeft k a) ⊓ F.comap (LinearMap.mulLeft k b)) + 2 * Module.finrank k N := by
  set K := F.comap (LinearMap.mulLeft k a) ⊓ F.comap (LinearMap.mulLeft k b)
  haveI : FiniteDimensional k F := Submodule.finiteDimensional_of_le hFN
  let ja : U →ₗ[k] N := ((LinearMap.mulLeft k a).comp U.subtype).codRestrict N
    (fun z => (hU z z.2).1)
  let jb : U →ₗ[k] N := ((LinearMap.mulLeft k b).comp U.subtype).codRestrict N
    (fun z => (hU z z.2).2)
  have hja : Function.Injective ja := by
    intro x y h
    have h' : a * (x : k[X]) = a * y := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel₀ ha h')
  haveI : FiniteDimensional k U := Module.Finite.of_injective ja hja
  let ka : K →ₗ[k] F := ((LinearMap.mulLeft k a).comp K.subtype).codRestrict F
    (fun z => (Submodule.mem_inf.1 z.2).1)
  have hka : Function.Injective ka := by
    intro x y h
    have h' : a * (x : k[X]) = a * y := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel₀ ha h')
  haveI : FiniteDimensional k K := Module.Finite.of_injective ka hka
  let F' : Submodule k N := F.comap N.subtype
  have hF' : Module.finrank k F' = Module.finrank k F :=
    (Submodule.comapSubtypeEquivOfLe hFN).finrank_eq
  have hq := Submodule.finrank_quotient_add_finrank F'
  let Φ : U →ₗ[k] (N ⧸ F') × (N ⧸ F') := LinearMap.prod (F'.mkQ.comp ja) (F'.mkQ.comp jb)
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hr := Submodule.finrank_le (LinearMap.range Φ)
  rw [Module.finrank_prod] at hr
  let ι : LinearMap.ker Φ →ₗ[k] K := (U.subtype.comp (LinearMap.ker Φ).subtype).codRestrict K
    (by
      intro z
      have hz := z.2
      rw [LinearMap.mem_ker] at hz
      have h1 := (Submodule.Quotient.mk_eq_zero F').1 (congrArg Prod.fst hz)
      have h2 := (Submodule.Quotient.mk_eq_zero F').1 (congrArg Prod.snd hz)
      exact Submodule.mem_inf.2 ⟨h1, h2⟩)
  have hι : Function.Injective ι := by
    intro x y h
    have h' := congrArg (fun t : K => (t : k[X])) h
    exact Subtype.ext (Subtype.ext h')
  have hk := LinearMap.finrank_le_finrank_of_injective hι
  omega


/-- Corollary T4 (pencil form): `F ⊆ N(w, B, f₀)`, `dim F = n`, `p ≥ 2` give a pencil with
`dim {z : az, bz ∈ F} ≥ 2n − m − 1`. -/
theorem exists_pencil_finrank_ker_ge_of_le_subalgebra_mul {k : Type*} [Field k] (n m p : ℕ) (w f₀ : k[X]) (hw : w ≠ 0)
    (hρ : w.natDegree ≤ m + 1) (hf₀ : IsCoprime f₀ w) (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p) (hp2 : 2 ≤ p)
    (N : Submodule k k[X]) (hN : ∀ f : k[X], f ∈ N ↔ f ∈ degreeLT k (m + 1) ∧
      ∃ b ∈ B, AdjoinRoot.mk w f = b * AdjoinRoot.mk w f₀)
    (F : Submodule k k[X]) (hFN : F ≤ N) (hdim : Module.finrank k F = n) :
    ∃ a b : k[X], LinearIndependent k ![a, b] ∧
      2 * n ≤ Module.finrank k ↥(F.comap (LinearMap.mulLeft k a) ⊓ F.comap (LinearMap.mulLeft k b)) + (m + 1) := by
  haveI : FiniteDimensional k (degreeLT k (m + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv k (m + 1)).symm
  haveI : FiniteDimensional k N :=
    Submodule.finiteDimensional_of_le (fun f hf => ((hN f).1 hf).1)
  have hNd := finrank_degreeLT_mk_mem_subalgebra_mul_eq m p w f₀ hw hρ hf₀ B hp N hN
  obtain ⟨a, b, hab, hU⟩ := exists_pencil_finrank_ker_subalgebra_mul_ge m p w f₀ hw hρ hf₀ B hp hp2 N hN
  have ha : a ≠ 0 := by simpa using (hab.ne_zero (0 : Fin 2))
  have hb : b ≠ 0 := by simpa using (hab.ne_zero (1 : Fin 2))
  have hH := exists_pencil_finrank_ker_ge_of_le_subalgebra_mul_aux_lemH F N (N.comap (LinearMap.mulLeft k a) ⊓ N.comap (LinearMap.mulLeft k b)) hFN a b ha hb (fun z hz => by
    rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap] at hz
    exact hz)
  refine ⟨a, b, hab, ?_⟩
  omega

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (n m p : ℕ) (w f₀ : k[X]) (hw : w ≠ 0)
    (hρ : w.natDegree ≤ m + 1) (hf₀ : IsCoprime f₀ w) (B : Subalgebra k (AdjoinRoot w))
    (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p) (hp2 : 2 ≤ p)
    (N : Submodule k k[X]) (hN : ∀ f : k[X], f ∈ N ↔ f ∈ degreeLT k (m + 1) ∧
      ∃ b ∈ B, AdjoinRoot.mk w f = b * AdjoinRoot.mk w f₀)
    (F : Submodule k k[X]) (hFN : F ≤ N) (hdim : Module.finrank k F = n) :
    ∃ a b : k[X], LinearIndependent k ![a, b] ∧
      2 * n ≤ Module.finrank k ↥(F.comap (LinearMap.mulLeft k a) ⊓ F.comap (LinearMap.mulLeft k b)) + (m + 1) :=
  DiazModulus.exists_pencil_finrank_ker_ge_of_le_subalgebra_mul n m p w f₀ hw hρ hf₀ B hp hp2 N hN F hFN hdim
