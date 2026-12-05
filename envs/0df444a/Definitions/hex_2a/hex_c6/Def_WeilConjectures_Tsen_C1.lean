-- Prove2me | Definitions.hex_2a.hex_c6.Def_WeilConjectures_Tsen_C1
-- name    : WeilConjectures_Tsen_C1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:26.724171+00:00
-- url     : https://prove2.me/theorems/2ac63a37-62dd-5cc7-86f7-1811b3075334
-- title:
--   Quasi-algebraically closed (C1) fields and surjectivity of norms
-- statement:
--   A field $K$ is **quasi-algebraically closed**, or $C_1$ (`IsC1 K`), if every homogeneous polynomial $f\in K[T_1,\dots,T_n]$ of degree $d$ with $0<d<n$ has a nontrivial zero in $K^n$.
--
--   - `IsC1.exists_zero`: the same for polynomials in variables indexed by any finite type $\sigma$ with $0<d<|\sigma|$.
--   - `substBasis`: for a finite extension $L/K$ with basis $(b_i)_{i<e}$, the substitution $T_j\mapsto\sum_i b_iT_{j,i}$, which preserves homogeneity of each degree.
--   - `IsC1.norm_surjective`: if $K$ is $C_1$ and $L/K$ is finite, every $a\in K^\times$ is a norm $N_{L/K}(z)$: one applies the $C_1$ property to the homogeneous form $N_{L/K}(\sum_i b_iT_i)-aT_0^{e}$ of degree $e$ in $e+1$ variables.
--
--   The file does not prove that finite extensions of $C_1$ fields are $C_1$; that statement is `WeilConjectures.Tsen.IsC1.of_finite`.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Section 13, definition of quasi-algebraically closed fields and 13.5(b) (Tsen's theorem), p. 86, and Proposition 13.6 with its proof, p. 86–87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_a4.Def_WeilConjectures_GaloisCohomology_Vanishing
import Definitions.hex_ac.hex_d8.Def_WeilConjectures_Tsen_NormForm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Quasi-algebraically closed (C1) fields and surjectivity of norms -/

noncomputable section

open MvPolynomial

namespace WeilConjectures.Tsen

/-- A field is `C₁` (quasi-algebraically closed) if every homogeneous polynomial of degree `d` in `n` variables with `0 < d < n` has a nonzero zero. -/
def IsC1 (K : Type) [Field K] : Prop :=
  ∀ (n d : ℕ) (f : MvPolynomial (Fin n) K), f.IsHomogeneous d → 0 < d → d < n →
    ∃ x : Fin n → K, x ≠ 0 ∧ eval x f = 0

lemma IsC1.exists_zero {K : Type} [Field K] (hK : IsC1 K) {σ : Type} [Fintype σ] {d : ℕ}
    (f : MvPolynomial σ K) (hf : f.IsHomogeneous d) (hd : 0 < d) (hdn : d < Fintype.card σ) :
    ∃ x : σ → K, x ≠ 0 ∧ eval x f = 0 := by
  let e := Fintype.equivFin σ
  obtain ⟨x, hx, hfx⟩ := hK _ d (rename e f) (hf.rename_isHomogeneous) hd hdn
  refine ⟨x ∘ e, fun h ↦ hx ?_, ?_⟩
  · funext i
    have := congr_fun h (e.symm i)
    simpa using this
  · rw [← hfx, eval_rename]

section Lang

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

local notation "e" => Module.finrank K L

variable (K) in

/-- Substitution of `∑ i, b i * X (j, i)` for each variable `X j`, where `b` is the chosen `K`-basis of `L`. -/
def substBasis {n : ℕ} (f : MvPolynomial (Fin n) L) : MvPolynomial (Fin n × Fin e) L :=
  aeval (fun j ↦ ∑ i, C ((bL K L) i) * X (j, i)) f

lemma isHomogeneous_substBasis {n d : ℕ} {f : MvPolynomial (Fin n) L} (hf : f.IsHomogeneous d) :
    (substBasis K f).IsHomogeneous d := by
  have := hf.aeval (fun j ↦ ∑ i, C ((bL K L) i) * X (j, i)) (n := 1) fun j ↦
    IsHomogeneous.sum _ _ _ fun i _ ↦ by simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  rw [one_mul] at this
  exact this

lemma eval_substBasis {n : ℕ} (f : MvPolynomial (Fin n) L) (y : Fin n × Fin e → K) :
    eval (fun t ↦ algebraMap K L (y t)) (substBasis K f) =
      eval (fun j ↦ ∑ i, y (j, i) • (bL K L) i) f := by
  show aeval (fun t ↦ algebraMap K L (y t)) (substBasis K f) =
    aeval (fun j ↦ ∑ i, y (j, i) • (bL K L) i) f
  rw [substBasis, aeval_eq_bind₁, aeval_bind₁]
  congr 2
  funext j
  simp [Algebra.smul_def, mul_comm]

theorem IsC1.norm_surjective (hK : IsC1 K) (a : K) (_ha : a ≠ 0) :
    ∃ z : L, Algebra.norm K z = a := by
  classical
  have he : 0 < e := Module.finrank_pos
  let g : MvPolynomial (Fin 1 × Fin e) K := normPoly (K := K) (substBasis K (X (0 : Fin 1)))
  have hg : g.IsHomogeneous (e * 1) :=
    isHomogeneous_normPoly (isHomogeneous_substBasis (isHomogeneous_X L (0 : Fin 1)))
  let h : MvPolynomial (Option (Fin 1 × Fin e)) K := rename some g - C a * X none ^ e
  have hh : h.IsHomogeneous e := by
    refine IsHomogeneous.sub ?_ (isHomogeneous_C_mul_X_pow a none e)
    simpa using hg.rename_isHomogeneous (f := some)
  obtain ⟨w, hw, hwz⟩ := hK.exists_zero h hh he (by simp)
  have hgeval : ∀ v : Fin 1 × Fin e → K,
      eval v g = Algebra.norm K (∑ i, v (0, i) • (bL K L) i) := fun v ↦ by
    simp only [g]
    rw [eval_normPoly, eval_substBasis, eval_X]
  have hwz' : eval (w ∘ some) g = a * w none ^ e := by
    simp only [h, map_sub, eval_rename, map_mul, eval_C, map_pow, eval_X] at hwz
    exact sub_eq_zero.1 hwz
  rw [hgeval] at hwz'
  by_cases ht : w none = 0
  · rw [ht, zero_pow he.ne', mul_zero, Algebra.norm_eq_zero_iff] at hwz'
    exfalso
    apply hw
    funext o
    rcases o with _ | ⟨j, i⟩
    · exact ht
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact Fintype.linearIndependent_iff.1 (bL K L).linearIndependent
        (fun i ↦ (w ∘ some) (0, i)) hwz' i
  · refine ⟨(w none)⁻¹ • ∑ i, (w ∘ some) (0, i) • (bL K L) i, ?_⟩
    rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, hwz', inv_pow, ← mul_assoc,
      mul_comm _ a, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht), mul_one]

end Lang

end WeilConjectures.Tsen


